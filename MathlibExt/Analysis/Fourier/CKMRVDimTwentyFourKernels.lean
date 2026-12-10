/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.CKMRVDimEightKernels
public import MathlibExt.Analysis.Fourier.ViazovskaDimTwentyFourEigenfuncs
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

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
`q_τ²` at `τ → i∞`, and at `z → i∞` they are `O(q_z)` with a `q_z`-coefficient that is itself
`O(q_τ²)` (the dimension-24 analogue of the order-`1` vanishing in dimension 8); among the ansatz
family these conditions determine the corrections uniquely.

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

Section 3 starts the bounds. Unlike dimension 8, the plus blocks stay bounded only through
cancellations at order `q²` in the cusp expansions, so it introduces first-order cusp jets
`CuspJet f a b` (`f = a + b q + O(q²)` on `{Im ≥ 1/2}`, closed under ring operations, with the
jets of `E₂, E₄, E₆, Δ`), and writes `Ga, Gb` as `cuspNumGa / (j(τ) - j(z))`,
`cuspNumGb / (j(τ) - j(z))` with numerators that are bounded on `{Im ≥ 1/2}²` (each `z`-factor is
a polynomial in `E₂, E₄, E₆` with vanishing jet over `Δ²`). This gives the plus-sector bounds
`kernel_plus_bounds_of_denom_bounds` in the shape of dimension 8.

For the minus sector the `w`-column carries `θ₂⁴ ~ 16 e^{πiw}` and `L_S(w)`, so the jets are taken
in the half-nome `x = e^{πiz}`: `XJet f a b c` (`f = a + b x + c x² + O(x³)` on `{Im ≥ 1/2}`), with
the jets of `θ₂⁴, θ₃, θ₄`, `λ` and `L_S = log(1 - λ)`. The numerator of `minusForm` times
`j(τ) - j(w)` splits as `γ(w) P(τ) + (b₁/Δ)(w) X(τ) + 2N c Δ(τ) Y(w)` (`minusForm_eq_cusp`), where
the `w`-factors are `O(e^{π Im w})` and the `τ`-factors are bounded (`A`-row) or `O(e^{-π Im τ})`
(`B`-row); the logarithm enters only through the bounded `L(τ) - πiτ` and `L_S(τ) = O(e^{-π Im τ})`.
This gives `kernel_minus_bounds_of_denom_bounds` and the six-kernel `kernel_bounds_of_denom_bounds`.

Section 4 collects inputs for the dimension-24 construction. `exists_plus_AB_tau_decay`: for fixed
`z`, `A₊(τ, z)` and `B₊(τ, z)` are `O(e^{-4π Im τ})`, i.e. their `q_τ`-expansions start at `q_τ²`
(the `q_τ⁰`-coefficients of `cuspNumGa`, `cuspNumGb` vanish by the identities `omega_zG_relA`,
`omega_zG_relB`). `exists_g3Plus_high_bound`, `exists_g3Minus_high_bound`: for fixed `τ`,
`‖g3± τ w‖ ≤ C (1 + ‖w‖)² e^{2π Im w}` for `Im w` large.

For the minus sector at `q²`, the theta coordinates `a = θ₂⁴`, `b = θ₄⁴` factor every `τ`-factor
with a power of `a = O(e^{-π Im τ})` (`mPell_fac`, `mXBNum_fac`, `mZNum_fac`, `mBr_fac`, and
`mX_A_mul_disc` for the `A`-row `X`), so all minus `τ`-factors are `O(q_τ)` uniformly
(`exists_q_bound_minus_tau_factors`). With the uniform `O(q_τ)` bounds for `cuspNumGa`,
`cuspNumGb` (`qBdd2_cuspNumGa`, `qBdd2_cuspNumGb`) this gives the uniform bound
`exists_kernel_AB_q_bound_of_jInv_bound`: `‖K(τ, z)‖ (e^{2π Im τ} + e^{2π Im z}) ≤
C e^{-2π Im τ} e^{π Im z}` for the four `A`/`B` kernels off the `j`-diagonal. Consequences:
`exists_minus_AB_tau_decay` (the minus analogue of `exists_plus_AB_tau_decay`), and with the
separation bound `exists_jInv_sub_lower_sep` and a maximum-modulus argument on a band around `τ`,
the contour bounds `exists_bound_on_line_one_AB_decay` and `exists_bound_hi_on_ray_AB_decay`
(the dimension-8 line and ray shapes times `e^{-2π Im τ}`).
The strip kernels `K_Z` (plus) and `P_S` (minus) of the `U₂` component close Section 4. Both
have the single denominator `j(τ) - j(z)` with numerators `O(e^{2π Im τ})` and
`O(e^{π Im τ} e^{π Im z})` (`exists_KZ_norm_mul_jInv_sub`, `exists_PSKer_norm_mul_jInv_sub`),
so they satisfy `StripDenBound`, and the generic `StripDenBound.ray_bd`, `.line_bd_any`,
`.detour_bd`, `.unif`, `.detour_unif` give every field of `StripKernelBounds` for both
(`stripKernelBounds_KZ`, `stripKernelBounds_PSKer`).
-/

open Complex Real Filter Topology
open UpperHalfPlane hiding I
open ModularForm EisensteinSeries ModularGroup SlashInvariantForm
open MathlibExt.Analysis.Fourier.ViazovskaDimEight hiding imPt imPt_im
open MathlibExt.Analysis.Fourier.CKMRVModularTools
open MathlibExt.Analysis.Fourier.CKMRVContourTools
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


/-! ### Section 3: bounds

#### Cusp jets -/

/-- The nome `q(z) = e^{2πiz}`. -/
def qn (z : ℍ) : ℂ := cexp (2 * π * I * (z : ℂ))

lemma norm_qn (z : ℍ) : ‖qn z‖ = Real.exp (-2 * π * z.im) := by
  simp only [qn, Complex.norm_exp]; congr 1
  have : (2 * π * I * (z : ℂ)) = ((2 * π : ℝ) : ℂ) * (I * (z : ℂ)) := by push_cast; ring
  rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]; ring

lemma norm_qn_le_one {z : ℍ} (hz : 1 / 2 ≤ z.im) : ‖qn z‖ ≤ 1 := by
  rw [norm_qn]; linarith [exp_neg_two_pi_mul_lt_of_half_le hz]

/-- `f = a + b q + O(q²)` uniformly on `{Im z ≥ 1/2}`. -/
def CuspJet (f : ℍ → ℂ) (a b : ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im → ‖f z - a - b * qn z‖ ≤ C * ‖qn z‖ ^ 2

namespace CuspJet

variable {f g : ℍ → ℂ} {a b a' b' : ℂ}

lemma const (c : ℂ) : CuspJet (fun _ => c) c 0 := ⟨0, le_rfl, fun z _ => by simp⟩

lemma congr_ab (h : CuspJet f a b) (ha : a = a') (hb : b = b') : CuspJet f a' b' := ha ▸ hb ▸ h

lemma congr_fun (h : CuspJet f a b) (hfg : ∀ z, f z = g z) : CuspJet g a b := by
  obtain ⟨C, hC, h⟩ := h; exact ⟨C, hC, fun z hz => hfg z ▸ h z hz⟩

lemma bound (h : CuspJet f a b) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℍ, 1 / 2 ≤ z.im → ‖f z‖ ≤ M := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨‖a‖ + ‖b‖ + C, by positivity, fun z hz => ?_⟩
  have hq := norm_qn_le_one hz
  have hq2 : ‖qn z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hq
  have h1 := h z hz
  have h2 : ‖b * qn z‖ ≤ ‖b‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hq
  have heq : f z = (f z - a - b * qn z) + a + b * qn z := by ring
  rw [heq]
  calc ‖(f z - a - b * qn z) + a + b * qn z‖
      ≤ ‖f z - a - b * qn z‖ + ‖a‖ + ‖b * qn z‖ := norm_add₃_le
    _ ≤ C * 1 + ‖a‖ + ‖b‖ := by gcongr; exact h1.trans (by gcongr)
    _ = ‖a‖ + ‖b‖ + C := by ring

lemma bound_q (h : CuspJet f 0 b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℍ, 1 / 2 ≤ z.im → ‖f z‖ ≤ M * ‖qn z‖ := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨‖b‖ + C, by positivity, fun z hz => ?_⟩
  have hq := norm_qn_le_one hz
  have h1 := h z hz
  have heq : f z = (f z - 0 - b * qn z) + b * qn z := by ring
  rw [heq]
  calc ‖(f z - 0 - b * qn z) + b * qn z‖ ≤ ‖f z - 0 - b * qn z‖ + ‖b * qn z‖ := norm_add_le _ _
    _ ≤ C * ‖qn z‖ ^ 2 + ‖b‖ * ‖qn z‖ := by rw [norm_mul]; gcongr
    _ ≤ C * ‖qn z‖ + ‖b‖ * ‖qn z‖ := by
        gcongr; nlinarith [norm_nonneg (qn z)]
    _ = (‖b‖ + C) * ‖qn z‖ := by ring

lemma bound_q2 (h : CuspJet f 0 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℍ, 1 / 2 ≤ z.im → ‖f z‖ ≤ M * ‖qn z‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun z hz => by simpa using h z hz⟩

lemma add (hf : CuspJet f a b) (hg : CuspJet g a' b') :
    CuspJet (fun z => f z + g z) (a + a') (b + b') := by
  obtain ⟨C, hC, hf⟩ := hf; obtain ⟨C', hC', hg⟩ := hg
  refine ⟨C + C', by positivity, fun z hz => ?_⟩
  have heq : f z + g z - (a + a') - (b + b') * qn z =
      (f z - a - b * qn z) + (g z - a' - b' * qn z) := by ring
  rw [heq]
  calc _ ≤ ‖f z - a - b * qn z‖ + ‖g z - a' - b' * qn z‖ := norm_add_le _ _
    _ ≤ C * ‖qn z‖ ^ 2 + C' * ‖qn z‖ ^ 2 := add_le_add (hf z hz) (hg z hz)
    _ = (C + C') * ‖qn z‖ ^ 2 := by ring

lemma neg (hf : CuspJet f a b) : CuspJet (fun z => -f z) (-a) (-b) := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨C, hC, fun z hz => ?_⟩
  have heq : -f z - -a - -b * qn z = -(f z - a - b * qn z) := by ring
  rw [heq, norm_neg]; exact hf z hz

lemma sub (hf : CuspJet f a b) (hg : CuspJet g a' b') :
    CuspJet (fun z => f z - g z) (a - a') (b - b') :=
  ((hf.add hg.neg).congr_fun fun z => by ring).congr_ab (by ring) (by ring)

lemma mul (hf : CuspJet f a b) (hg : CuspJet g a' b') :
    CuspJet (fun z => f z * g z) (a * a') (a * b' + b * a') := by
  obtain ⟨M, hM, hgM⟩ := hg.bound
  obtain ⟨C, hC, hf⟩ := hf; obtain ⟨C', hC', hg⟩ := hg
  refine ⟨C * M + (‖a‖ + ‖b‖) * C' + ‖b‖ * ‖b'‖, by positivity, fun z hz => ?_⟩
  have hq := norm_qn_le_one hz
  have heq : f z * g z - a * a' - (a * b' + b * a') * qn z =
      (f z - a - b * qn z) * g z + (a + b * qn z) * (g z - a' - b' * qn z) +
        b * b' * qn z ^ 2 := by ring
  have hab : ‖a + b * qn z‖ ≤ ‖a‖ + ‖b‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]; gcongr; exact mul_le_of_le_one_right (norm_nonneg _) hq
  rw [heq]
  calc _ ≤ ‖(f z - a - b * qn z) * g z‖ + ‖(a + b * qn z) * (g z - a' - b' * qn z)‖ +
        ‖b * b' * qn z ^ 2‖ := norm_add₃_le
    _ ≤ (C * ‖qn z‖ ^ 2) * M + (‖a‖ + ‖b‖) * (C' * ‖qn z‖ ^ 2) + ‖b‖ * ‖b'‖ * ‖qn z‖ ^ 2 := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
        gcongr
        · exact hf z hz
        · exact hgM z hz
        · exact hg z hz
    _ = _ := by ring

lemma pow (hf : CuspJet f a b) (n : ℕ) :
    CuspJet (fun z => f z ^ n) (a ^ n) (n * a ^ (n - 1) * b) := by
  induction n with
  | zero => exact ((const 1).congr_fun fun z => by simp).congr_ab (by simp) (by simp)
  | succ n ih =>
    refine ((ih.mul hf).congr_fun fun z => by ring).congr_ab (by ring) ?_
    rcases n with _ | n
    · norm_num
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]; ring

lemma const_mul (hf : CuspJet f a b) (c : ℂ) : CuspJet (fun z => c * f z) (c * a) (c * b) :=
  (((const c).mul hf).congr_fun fun z => rfl).congr_ab rfl (by ring)

end CuspJet

private lemma nat_pow_six_le_64_mul_12_pow (n : ℕ) :
    (n + 2 : ℝ) ^ 6 ≤ 64 * (12 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have hstep : ((k + 1 + 2 : ℕ) : ℝ) ^ 6 ≤ 12 * ((k + 2 : ℕ) : ℝ) ^ 6 := by
      have hk : (2 : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
      have hratio : ((k + 1 + 2 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * ((k + 2 : ℕ) : ℝ) := by
        push_cast; linarith
      calc ((k + 1 + 2 : ℕ) : ℝ) ^ 6
          ≤ ((3 / 2 : ℝ) * ((k + 2 : ℕ) : ℝ)) ^ 6 := by gcongr
        _ = (729 / 64 : ℝ) * ((k + 2 : ℕ) : ℝ) ^ 6 := by ring
        _ ≤ 12 * ((k + 2 : ℕ) : ℝ) ^ 6 := by gcongr; norm_num
    have hcast1 : ((k + 1 : ℕ) + 2 : ℝ) = ((k + 1 + 2 : ℕ) : ℝ) := by push_cast; ring
    have hcast2 : ((k : ℝ) + 2) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast1]
    calc ((k + 1 + 2 : ℕ) : ℝ) ^ 6 ≤ 12 * ((k + 2 : ℕ) : ℝ) ^ 6 := hstep
      _ = 12 * ((k : ℝ) + 2) ^ 6 := by rw [hcast2]
      _ ≤ 12 * (64 * (12 : ℝ) ^ k) := by gcongr
      _ = 64 * (12 : ℝ) ^ (k + 1) := by ring

private lemma norm_tsum_sigma_tail_le {k : ℕ} (hk : k ≤ 5) {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ‖∑' n : ℕ, (ArithmeticFunction.sigma k (n + 2) : ℂ) *
        cexp (2 * π * I * (z : ℂ)) ^ (n + 2)‖ ≤ 320 * Real.exp (-4 * π * z.im) := by
  set q := cexp (2 * π * I * (z : ℂ))
  have hqn : ‖q‖ = Real.exp (-2 * π * z.im) := by
    simp only [q, Complex.norm_exp]; congr 1
    have : (2 * π * I * (z : ℂ)) = ((2 * π : ℝ) : ℂ) * (I * (z : ℂ)) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]; ring
  have hq_pos : 0 < ‖q‖ := by rw [hqn]; exact Real.exp_pos _
  have hq_lt : ‖q‖ < 1 / 16 := by rw [hqn]; exact exp_neg_two_pi_mul_lt_of_half_le hz
  have h12q : 12 * ‖q‖ < 3 / 4 := by linarith
  have hle : ∀ n : ℕ,
      ‖(ArithmeticFunction.sigma k (n + 2) : ℂ) * q ^ (n + 2)‖ ≤
        64 * ‖q‖ ^ 2 * (12 * ‖q‖) ^ n := by
    intro n
    rw [norm_mul, Complex.norm_natCast, norm_pow]
    have hsig : (ArithmeticFunction.sigma k (n + 2) : ℝ) ≤ (n + 2 : ℝ) ^ 6 := by
      have h1 : ArithmeticFunction.sigma k (n + 2) ≤ (n + 2) ^ (k + 1) :=
        ArithmeticFunction.sigma_le_pow_succ k (n + 2)
      have h2 : (n + 2) ^ (k + 1) ≤ (n + 2) ^ 6 :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast h1.trans h2
    have h6 := nat_pow_six_le_64_mul_12_pow n
    calc (ArithmeticFunction.sigma k (n + 2) : ℝ) * ‖q‖ ^ (n + 2)
        ≤ (64 * (12 : ℝ) ^ n) * ‖q‖ ^ (n + 2) := by gcongr; exact hsig.trans h6
      _ = 64 * ‖q‖ ^ 2 * (12 * ‖q‖) ^ n := by rw [pow_add, mul_pow]; ring
  have hgeom : Summable fun n : ℕ => 64 * ‖q‖ ^ 2 * (12 * ‖q‖) ^ n :=
    (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
  have hns : Summable fun n : ℕ => ‖(ArithmeticFunction.sigma k (n + 2) : ℂ) * q ^ (n + 2)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hgeom
  have hsq : ‖q‖ ^ 2 = Real.exp (-4 * π * z.im) := by
    rw [hqn, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc ‖∑' n : ℕ, (ArithmeticFunction.sigma k (n + 2) : ℂ) * q ^ (n + 2)‖
      ≤ ∑' n : ℕ, ‖(ArithmeticFunction.sigma k (n + 2) : ℂ) * q ^ (n + 2)‖ :=
        norm_tsum_le_tsum_norm hns
    _ ≤ ∑' n : ℕ, 64 * ‖q‖ ^ 2 * (12 * ‖q‖) ^ n := hns.tsum_le_tsum hle hgeom
    _ = 64 * ‖q‖ ^ 2 / (1 - 12 * ‖q‖) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]; ring
    _ ≤ 320 * ‖q‖ ^ 2 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg ‖q‖]
    _ = 320 * Real.exp (-4 * π * z.im) := by rw [hsq]

private lemma summable_sigma_mul_cexp_pow {k : ℕ} (hk : 2 ≤ k) (z : ℍ) :
    Summable fun n : ℕ => (ArithmeticFunction.sigma (k - 1) n : ℂ) *
      cexp (2 * π * I * (z : ℂ)) ^ n := by
  set q := cexp (2 * π * I * (z : ℂ))
  have hqn : ‖q‖ = Real.exp (-2 * π * z.im) := by
    simp only [q, Complex.norm_exp]; congr 1
    have : (2 * π * I * (z : ℂ)) = ((2 * π : ℝ) : ℂ) * (I * (z : ℂ)) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]; ring
  have hq_lt : ‖q‖ < 1 := by
    rw [hqn, Real.exp_lt_one_iff]
    have : 0 < 2 * π * z.im := by positivity [Real.pi_pos, z.im_pos]
    linarith
  have hpow : Summable fun n : ℕ => (n : ℝ) ^ k * ‖q‖ ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one k (by simpa [Real.norm_of_nonneg (norm_nonneg q)])
  refine Summable.of_norm_bounded hpow fun n => ?_
  rw [norm_mul, Complex.norm_natCast, norm_pow]
  have hsig : (ArithmeticFunction.sigma (k - 1) n : ℝ) ≤ (n : ℝ) ^ k := by
    have h1 := ArithmeticFunction.sigma_le_pow_succ (k - 1) n
    have h2 : k - 1 + 1 = k := by omega
    rw [h2] at h1
    exact_mod_cast h1
  gcongr

private lemma jet_qn_aux (z : ℍ) :
    Real.exp (-4 * π * z.im) = ‖qn z‖ ^ 2 := by
  rw [norm_qn, ← Real.exp_nat_mul]; congr 1; push_cast; ring

lemma cuspJet_E2 : CuspJet E2 1 (-24) := by
  refine ⟨24 * 320, by norm_num, fun z hz => ?_⟩
  set q := cexp (2 * π * I * (z : ℂ))
  have htail : E2 z - (1 - 24 * q) =
      -24 * ∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 2) : ℂ) * q ^ (n + 2) := by
    rw [E2_eq_tsum_cexp]
    have hS : Summable fun n : ℕ =>
        (ArithmeticFunction.sigma 1 (n + 1) : ℂ) * q ^ (n + 1) :=
      (summable_nat_add_iff 1).mpr (summable_sigma_mul_cexp_pow (k := 2) (by norm_num) z)
    rw [tsum_pnat_eq_tsum_succ (f := fun n => (ArithmeticFunction.sigma 1 n : ℂ) * q ^ n),
      hS.tsum_eq_zero_add]
    have hs1 : ArithmeticFunction.sigma 1 1 = 1 := by decide
    simp only [zero_add, hs1, Nat.cast_one, one_mul, pow_one]; ring
  have heq : E2 z - 1 - -24 * qn z = E2 z - (1 - 24 * q) := by simp only [qn, q]; ring
  rw [heq, htail, norm_mul, norm_neg, Complex.norm_ofNat, ← jet_qn_aux z]
  have := norm_tsum_sigma_tail_le (k := 1) (by norm_num) hz
  nlinarith

lemma cuspJet_E₄ : CuspJet E₄ 1 240 := by
  refine ⟨240 * 320, by norm_num, fun z hz => ?_⟩
  set q := cexp (2 * π * I * (z : ℂ))
  have htail : E₄ z - (1 + 240 * q) =
      240 * ∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 2) : ℂ) * q ^ (n + 2) := by
    have h := EisensteinSeries.q_expansion_bernoulli (k := 4) (by norm_num) ⟨2, rfl⟩ z
    have hb4 : bernoulli 4 = -1 / 30 := by decide +kernel
    have hcoeff : (2 * ((4 : ℕ) : ℂ) / (bernoulli 4 : ℂ)) = -240 := by
      rw [hb4]; push_cast; norm_num
    change E (by norm_num : 3 ≤ 4) z - _ = _
    rw [h, hcoeff]; simp_rw [zpow_natCast]
    have hS : Summable fun n : ℕ => (ArithmeticFunction.sigma 3 (n + 1) : ℂ) * q ^ (n + 1) :=
      (summable_nat_add_iff 1).mpr (summable_sigma_mul_cexp_pow (k := 4) (by norm_num) z)
    rw [tsum_pnat_eq_tsum_succ (f := fun n => (ArithmeticFunction.sigma 3 n : ℂ) * q ^ n),
      hS.tsum_eq_zero_add]
    have hs1 : ArithmeticFunction.sigma 3 1 = 1 := by decide
    simp only [zero_add, hs1, Nat.cast_one, one_mul, pow_one]; ring
  have heq : E₄ z - 1 - 240 * qn z = E₄ z - (1 + 240 * q) := by simp only [qn, q]; ring
  rw [heq, htail, norm_mul, Complex.norm_ofNat, ← jet_qn_aux z]
  have := norm_tsum_sigma_tail_le (k := 3) (by norm_num) hz
  nlinarith

lemma cuspJet_E₆ : CuspJet E₆ 1 (-504) := by
  refine ⟨504 * 320, by norm_num, fun z hz => ?_⟩
  set q := cexp (2 * π * I * (z : ℂ))
  have htail : E₆ z - (1 - 504 * q) =
      -504 * ∑' n : ℕ, (ArithmeticFunction.sigma 5 (n + 2) : ℂ) * q ^ (n + 2) := by
    have h := EisensteinSeries.q_expansion_bernoulli (k := 6) (by norm_num) ⟨3, rfl⟩ z
    have hb6 : bernoulli 6 = 1 / 42 := by decide +kernel
    have hcoeff : (2 * ((6 : ℕ) : ℂ) / (bernoulli 6 : ℂ)) = 504 := by
      rw [hb6]; push_cast; norm_num
    change E (by norm_num : 3 ≤ 6) z - _ = _
    rw [h, hcoeff]; simp_rw [zpow_natCast]
    have hS : Summable fun n : ℕ => (ArithmeticFunction.sigma 5 (n + 1) : ℂ) * q ^ (n + 1) :=
      (summable_nat_add_iff 1).mpr (summable_sigma_mul_cexp_pow (k := 6) (by norm_num) z)
    rw [tsum_pnat_eq_tsum_succ (f := fun n => (ArithmeticFunction.sigma 5 n : ℂ) * q ^ n),
      hS.tsum_eq_zero_add]
    have hs1 : ArithmeticFunction.sigma 5 1 = 1 := by decide
    simp only [zero_add, hs1, Nat.cast_one, one_mul, pow_one]; ring
  have heq : E₆ z - 1 - -504 * qn z = E₆ z - (1 - 504 * q) := by simp only [qn, q]; ring
  rw [heq, htail, norm_mul, norm_neg, Complex.norm_ofNat, ← jet_qn_aux z]
  have := norm_tsum_sigma_tail_le (k := 5) (by norm_num) hz
  nlinarith

lemma cuspJet_disc : CuspJet ModularForm.discriminant 0 1 :=
  ((((cuspJet_E₄.pow 3).sub (cuspJet_E₆.pow 2)).const_mul (1 / 1728)).congr_fun fun z => by
    have h := jInv_sub_1728 z
    have hz := ModularForm.discriminant_ne_zero z
    unfold jInv at h
    field_simp at h
    linear_combination (1 / 1728 : ℂ) * h).congr_ab (by norm_num) (by norm_num)

/-! #### Bounded two-variable functions on `{Im ≥ 1/2}²` -/

/-- `F` is bounded on `{Im τ ≥ 1/2} × {Im z ≥ 1/2}`. -/
def Bdd2 (F : ℍ → ℍ → ℂ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ τ z : ℍ, 1 / 2 ≤ τ.im → 1 / 2 ≤ z.im → ‖F τ z‖ ≤ M

namespace Bdd2

variable {F G : ℍ → ℍ → ℂ}

lemma add (hF : Bdd2 F) (hG : Bdd2 G) : Bdd2 fun τ z => F τ z + G τ z := by
  obtain ⟨M, hM, hF⟩ := hF; obtain ⟨M', hM', hG⟩ := hG
  exact ⟨M + M', by positivity, fun τ z hτ hz =>
    (norm_add_le _ _).trans (add_le_add (hF τ z hτ hz) (hG τ z hτ hz))⟩

lemma sub (hF : Bdd2 F) (hG : Bdd2 G) : Bdd2 fun τ z => F τ z - G τ z := by
  obtain ⟨M, hM, hF⟩ := hF; obtain ⟨M', hM', hG⟩ := hG
  exact ⟨M + M', by positivity, fun τ z hτ hz =>
    (norm_sub_le _ _).trans (add_le_add (hF τ z hτ hz) (hG τ z hτ hz))⟩

lemma mul (hF : Bdd2 F) (hG : Bdd2 G) : Bdd2 fun τ z => F τ z * G τ z := by
  obtain ⟨M, hM, hF⟩ := hF; obtain ⟨M', hM', hG⟩ := hG
  refine ⟨M * M', by positivity, fun τ z hτ hz => ?_⟩
  rw [norm_mul]; exact mul_le_mul (hF τ z hτ hz) (hG τ z hτ hz) (norm_nonneg _) hM

lemma left {f : ℍ → ℂ} (hf : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℍ, 1 / 2 ≤ z.im → ‖f z‖ ≤ M) :
    Bdd2 fun τ _ => f τ := by
  obtain ⟨M, hM, hf⟩ := hf; exact ⟨M, hM, fun τ _ hτ _ => hf τ hτ⟩

lemma right {f : ℍ → ℂ} (hf : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℍ, 1 / 2 ≤ z.im → ‖f z‖ ≤ M) :
    Bdd2 fun _ z => f z := by
  obtain ⟨M, hM, hf⟩ := hf; exact ⟨M, hM, fun _ z _ hz => hf z hz⟩

lemma const (c : ℂ) : Bdd2 fun _ _ => c := ⟨‖c‖, norm_nonneg _, fun _ _ _ _ => le_rfl⟩

end Bdd2

lemma norm_disc_ge (z : ℍ) (hz : 1 / 2 ≤ z.im) :
    (1 / (2 : ℝ) ^ 40) * ‖qn z‖ ≤ ‖ModularForm.discriminant z‖ := by
  rw [norm_qn]; exact (norm_discriminant_bounds_of_half_le hz).1

lemma CuspJet.bound_div_disc {f : ℍ → ℂ} {b : ℂ} (h : CuspJet f 0 b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℍ, 1 / 2 ≤ z.im → ‖f z / ModularForm.discriminant z‖ ≤ M := by
  obtain ⟨M, hM, h⟩ := h.bound_q
  refine ⟨M * 2 ^ 40, by positivity, fun z hz => ?_⟩
  have hq : 0 < ‖qn z‖ := by rw [norm_qn]; exact Real.exp_pos _
  have hd := norm_disc_ge z hz
  rw [norm_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) hd)]
  calc ‖f z‖ ≤ M * ‖qn z‖ := h z hz
    _ = M * 2 ^ 40 * ((1 / (2 : ℝ) ^ 40) * ‖qn z‖) := by field_simp
    _ ≤ M * 2 ^ 40 * ‖ModularForm.discriminant z‖ := by gcongr

lemma CuspJet.bound_div_disc_sq {f : ℍ → ℂ} (h : CuspJet f 0 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
      ‖f z / ModularForm.discriminant z ^ 2‖ ≤ M := by
  obtain ⟨M, hM, h⟩ := h.bound_q2
  refine ⟨M * (2 ^ 40) ^ 2, by positivity, fun z hz => ?_⟩
  have hq : 0 < ‖qn z‖ := by rw [norm_qn]; exact Real.exp_pos _
  have hd := norm_disc_ge z hz
  rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (lt_of_lt_of_le (by positivity) hd) 2)]
  calc ‖f z‖ ≤ M * ‖qn z‖ ^ 2 := h z hz
    _ = M * (2 ^ 40) ^ 2 * ((1 / (2 : ℝ) ^ 40) * ‖qn z‖) ^ 2 := by field_simp
    _ ≤ M * (2 ^ 40) ^ 2 * ‖ModularForm.discriminant z‖ ^ 2 := by gcongr

/-! #### Plus-sector cusp factorization -/

/-- `z`-side factor `-E₄ (288Δ + E₂²E₄² - E₄³) / (288Δ²)` (bounded at `i∞`). -/
def zG2 (z : ℍ) : ℂ :=
  -(E₄ z * (288 * ModularForm.discriminant z + E2 z ^ 2 * E₄ z ^ 2 - E₄ z ^ 3)) /
    (288 * ModularForm.discriminant z ^ 2)

/-- `z`-side factor `(1008ΔE₂² - 720ΔE₄ + E₂²E₄³ - E₄⁴) / (288Δ²)` (bounded at `i∞`). -/
def zG3 (z : ℍ) : ℂ :=
  (1008 * ModularForm.discriminant z * E2 z ^ 2 - 720 * ModularForm.discriminant z * E₄ z +
    E2 z ^ 2 * E₄ z ^ 3 - E₄ z ^ 4) / (288 * ModularForm.discriminant z ^ 2)

/-- `z`-side factor `-E₄² (7E₂²E₄ - 2E₂E₆ - 5E₄²) / (2Δ²)` (bounded at `i∞`). -/
def zG4 (z : ℍ) : ℂ :=
  -(E₄ z ^ 2 * (7 * E2 z ^ 2 * E₄ z - 2 * E2 z * E₆ z - 5 * E₄ z ^ 2)) /
    (2 * ModularForm.discriminant z ^ 2)

/-- `z`-side factor `(288ΔE₂² + E₂²E₄³ - E₄⁴) / (288Δ²)` (bounded at `i∞`). -/
def zG5 (z : ℍ) : ℂ :=
  (288 * ModularForm.discriminant z * E2 z ^ 2 + E2 z ^ 2 * E₄ z ^ 3 - E₄ z ^ 4) /
    (288 * ModularForm.discriminant z ^ 2)

/-- `τ`-side factor `E₄⁴ (E₄² - E₂E₆) / Δ` (bounded at `i∞`). -/
def tFA (τ : ℍ) : ℂ := E₄ τ ^ 4 * (E₄ τ ^ 2 - E2 τ * E₆ τ) / ModularForm.discriminant τ

/-- `τ`-side factor `E₄⁴ (E₂²E₆ - 2E₂E₄² + E₄E₆) / Δ` (bounded at `i∞`). -/
def tFB (τ : ℍ) : ℂ :=
  E₄ τ ^ 4 * (E2 τ ^ 2 * E₆ τ - 2 * E2 τ * E₄ τ ^ 2 + E₄ τ * E₆ τ) / ModularForm.discriminant τ

/-- Bounded numerator of `Ga` over `j(τ) - j(z)`. -/
def cuspNumGa (τ z : ℍ) : ℂ :=
  tFA τ * omega z + E2 τ * E₄ τ * E₆ τ * zG2 z + E₄ τ ^ 3 * zG3 z +
    ModularForm.discriminant τ * zG4 z

/-- Bounded numerator of `Gb` over `j(τ) - j(z)`. -/
def cuspNumGb (τ z : ℍ) : ℂ :=
  tFB τ * omega z - E2 τ ^ 2 * E₄ τ * E₆ τ * zG2 z - 2 * E2 τ * E₄ τ ^ 3 * zG3 z -
    2 * E2 τ * ModularForm.discriminant τ * zG4 z + E₄ τ ^ 2 * E₆ τ * zG5 z

theorem Ga_eq_cusp_factor (τ z : ℍ) (hne : jInv τ ≠ jInv z) :
    Ga τ z = cuspNumGa τ z / (jInv τ - jInv z) := by
  have hτ := ModularForm.discriminant_ne_zero τ
  have hz := ModularForm.discriminant_ne_zero z
  have hu : jInv τ - jInv z ≠ 0 := sub_ne_zero.mpr hne
  rw [eq_div_iff hu]
  unfold Ga KA KZ K10 K12 cuspNumGa tFA zG2 zG3 zG4
  unfold MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.omega
  field_simp
  unfold jInv
  field_simp
  ring

theorem Gb_eq_cusp_factor (τ z : ℍ) (hne : jInv τ ≠ jInv z) :
    Gb τ z = cuspNumGb τ z / (jInv τ - jInv z) := by
  have hτ := ModularForm.discriminant_ne_zero τ
  have hz := ModularForm.discriminant_ne_zero z
  have hu : jInv τ - jInv z ≠ 0 := sub_ne_zero.mpr hne
  rw [eq_div_iff hu]
  unfold Gb KA KZ KB K10 K12 K14 cuspNumGb tFB zG2 zG3 zG4 zG5
  unfold MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.omega
  field_simp
  unfold jInv
  field_simp
  ring

/-- Bounded on `{Im z ≥ 1/2}`. -/
def BddH (f : ℍ → ℂ) : Prop := ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℍ, 1 / 2 ≤ z.im → ‖f z‖ ≤ M

lemma BddH.const_mul {f g : ℍ → ℂ} (hf : BddH f) (c : ℂ) (hg : ∀ z, g z = c * f z) : BddH g := by
  obtain ⟨M, hM, hf⟩ := hf
  exact ⟨‖c‖ * M, by positivity, fun z hz => by
    rw [hg, norm_mul]; exact mul_le_mul_of_nonneg_left (hf z hz) (norm_nonneg _)⟩

lemma bddH_zG2 : BddH zG2 := by
  have hj : CuspJet (fun z => E₄ z * (288 * ModularForm.discriminant z +
      E2 z ^ 2 * E₄ z ^ 2 - E₄ z ^ 3)) 0 0 :=
    (cuspJet_E₄.mul ((((cuspJet_disc.const_mul 288).add ((cuspJet_E2.pow 2).mul
      (cuspJet_E₄.pow 2))).sub (cuspJet_E₄.pow 3)))).congr_ab (by norm_num) (by norm_num)
  exact BddH.const_mul hj.bound_div_disc_sq (-1 / 288) fun z => by unfold zG2; ring

lemma bddH_zG3 : BddH zG3 := by
  have hj : CuspJet (fun z => 1008 * ModularForm.discriminant z * E2 z ^ 2 -
      720 * ModularForm.discriminant z * E₄ z + E2 z ^ 2 * E₄ z ^ 3 - E₄ z ^ 4) 0 0 :=
    ((((((cuspJet_disc.const_mul 1008).mul (cuspJet_E2.pow 2)).sub
      ((cuspJet_disc.const_mul 720).mul cuspJet_E₄)).add ((cuspJet_E2.pow 2).mul
      (cuspJet_E₄.pow 3))).sub (cuspJet_E₄.pow 4))).congr_ab (by norm_num) (by norm_num)
  exact BddH.const_mul hj.bound_div_disc_sq (1 / 288) fun z => by unfold zG3; ring

lemma bddH_zG4 : BddH zG4 := by
  have hj : CuspJet (fun z => E₄ z ^ 2 * (7 * E2 z ^ 2 * E₄ z - 2 * E2 z * E₆ z -
      5 * E₄ z ^ 2)) 0 0 :=
    ((cuspJet_E₄.pow 2).mul (((((cuspJet_E2.pow 2).const_mul 7).mul cuspJet_E₄).sub
      ((cuspJet_E2.const_mul 2).mul cuspJet_E₆)).sub
        ((cuspJet_E₄.pow 2).const_mul 5))).congr_ab (by norm_num) (by norm_num)
  exact BddH.const_mul hj.bound_div_disc_sq (-1 / 2) fun z => by unfold zG4; ring

lemma bddH_zG5 : BddH zG5 := by
  have hj : CuspJet (fun z => 288 * ModularForm.discriminant z * E2 z ^ 2 +
      E2 z ^ 2 * E₄ z ^ 3 - E₄ z ^ 4) 0 0 :=
    ((((cuspJet_disc.const_mul 288).mul (cuspJet_E2.pow 2)).add ((cuspJet_E2.pow 2).mul
      (cuspJet_E₄.pow 3))).sub (cuspJet_E₄.pow 4)).congr_ab (by norm_num) (by norm_num)
  exact BddH.const_mul hj.bound_div_disc_sq (1 / 288) fun z => by unfold zG5; ring

lemma bddH_omega : BddH MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.omega := by
  have hj : CuspJet (fun z => E₄ z - E2 z ^ 2) 0 288 :=
    (cuspJet_E₄.sub (cuspJet_E2.pow 2)).congr_ab (by norm_num) (by norm_num)
  exact BddH.const_mul hj.bound_div_disc (1 / 288) fun z => by
    unfold MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.omega; ring

lemma bddH_tFA : BddH tFA := by
  have hj : CuspJet (fun z => E₄ z ^ 4 * (E₄ z ^ 2 - E2 z * E₆ z)) 0 1008 :=
    ((cuspJet_E₄.pow 4).mul ((cuspJet_E₄.pow 2).sub (cuspJet_E2.mul cuspJet_E₆))).congr_ab
      (by norm_num) (by norm_num)
  exact BddH.const_mul hj.bound_div_disc 1 fun z => by unfold tFA; ring

lemma bddH_tFB : BddH tFB := by
  have hj : CuspJet (fun z => E₄ z ^ 4 * (E2 z ^ 2 * E₆ z - 2 * E2 z * E₄ z ^ 2 +
      E₄ z * E₆ z)) 0 (-1728) :=
    ((cuspJet_E₄.pow 4).mul ((((cuspJet_E2.pow 2).mul cuspJet_E₆).sub
      ((cuspJet_E2.const_mul 2).mul (cuspJet_E₄.pow 2))).add
        (cuspJet_E₄.mul cuspJet_E₆))).congr_ab (by norm_num) (by norm_num)
  exact BddH.const_mul hj.bound_div_disc 1 fun z => by unfold tFB; ring

lemma BddH.of_jet {f : ℍ → ℂ} {a b : ℂ} (h : CuspJet f a b) : BddH f := h.bound

theorem bdd2_cuspNumGa : Bdd2 cuspNumGa := by
  have h2 := BddH.of_jet cuspJet_E2
  have h4 := BddH.of_jet cuspJet_E₄
  have h6 := BddH.of_jet cuspJet_E₆
  have hD := BddH.of_jet cuspJet_disc
  have := ((((Bdd2.left bddH_tFA).mul (Bdd2.right bddH_omega)).add
    ((((Bdd2.left h2).mul (Bdd2.left h4)).mul (Bdd2.left h6)).mul (Bdd2.right bddH_zG2))).add
    ((((Bdd2.left h4).mul (Bdd2.left h4)).mul (Bdd2.left h4)).mul (Bdd2.right bddH_zG3))).add
    ((Bdd2.left hD).mul (Bdd2.right bddH_zG4))
  obtain ⟨M, hM, h⟩ := this
  refine ⟨M, hM, fun τ z hτ hz => ?_⟩
  have h' := h τ z hτ hz
  dsimp only at h'
  unfold cuspNumGa
  convert h' using 2
  ring

theorem bdd2_cuspNumGb : Bdd2 cuspNumGb := by
  have h2 := Bdd2.left (BddH.of_jet cuspJet_E2)
  have h4 := Bdd2.left (BddH.of_jet cuspJet_E₄)
  have h6 := Bdd2.left (BddH.of_jet cuspJet_E₆)
  have hD := Bdd2.left (BddH.of_jet cuspJet_disc)
  have := (((((Bdd2.left bddH_tFB).mul (Bdd2.right bddH_omega)).sub
    ((((h2.mul h2).mul h4).mul h6).mul (Bdd2.right bddH_zG2))).sub
    ((((Bdd2.const 2).mul h2).mul ((h4.mul h4).mul h4)).mul (Bdd2.right bddH_zG3))).sub
    ((((Bdd2.const 2).mul h2).mul hD).mul (Bdd2.right bddH_zG4))).add
    (((h4.mul h4).mul h6).mul (Bdd2.right bddH_zG5))
  obtain ⟨M, hM, h⟩ := this
  refine ⟨M, hM, fun τ z hτ hz => ?_⟩
  have h' := h τ z hτ hz
  dsimp only at h'
  unfold cuspNumGb
  convert h' using 2
  ring

private lemma norm_tau_le_exp_pi {R : ℝ} {τ : ℍ} (hR : 0 ≤ R) (hre : |τ.re| ≤ R) :
    ‖(τ : ℂ)‖ ≤ (R + 1) * Real.exp (π * τ.im) := by
  have h1 : ‖(τ : ℂ)‖ ≤ |τ.re| + |τ.im| := Complex.norm_le_abs_re_add_abs_im (τ : ℂ)
  rw [abs_of_pos τ.im_pos] at h1
  have h2 : 1 + τ.im ≤ Real.exp (π * τ.im) := by
    have := Real.add_one_le_exp (π * τ.im)
    nlinarith [Real.two_le_pi, τ.im_pos]
  have h3 : (1 : ℝ) ≤ Real.exp (π * τ.im) := Real.one_le_exp (by positivity)
  nlinarith

/-- Plus-sector bounds from the `j`-denominator bound alone. -/
theorem kernel_plus_bounds_of_jInv_bound {R c : ℝ} (hR : 0 ≤ R) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ z : ℍ, 1 / 2 ≤ τ.im → 1 / 2 ≤ z.im → |τ.re| ≤ R →
      c * (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im)) ≤ ‖jInv τ - jInv z‖ →
      ‖APlusKer τ z‖ ≤ C * Real.exp (-π * z.im) ∧
      ‖BPlusKer τ z‖ ≤ C * Real.exp (-π * z.im) ∧
      ‖PhiPlus τ z‖ ≤ C * Real.exp (-π * z.im) := by
  obtain ⟨Ma, hMa, hNa⟩ := bdd2_cuspNumGa
  obtain ⟨Mb, hMb, hNb⟩ := bdd2_cuspNumGb
  set K_a : ℝ := Ma / c
  set K_b : ℝ := Mb / c
  set C₀ : ℝ := (π / 3) * K_a + (π / 18) * K_b + (π ^ 2 / 18) * (R + 1) * K_b + 1
  refine ⟨C₀, by positivity [Real.pi_pos], fun τ z hτ hz hre hD1 => ?_⟩
  set S : ℝ := Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im)
  have hS : 0 < S := by positivity
  have hj_ne : jInv τ ≠ jInv z := fun heq => by
    rw [heq, sub_self, norm_zero] at hD1
    linarith [mul_pos hc hS]
  have hτ_norm := norm_tau_le_exp_pi hR hre
  have hraw : ∀ (N : ℂ) (M : ℝ), ‖N‖ ≤ M → ‖N / (jInv τ - jInv z)‖ ≤ M / c * S⁻¹ := by
    intro N M hN
    rw [norm_div]
    calc ‖N‖ / ‖jInv τ - jInv z‖ ≤ M / (c * S) := by
          gcongr
          exact (norm_nonneg _).trans hN
      _ = M / c * S⁻¹ := by field_simp
  have hinv : S⁻¹ ≤ Real.exp (-π * z.im) := by
    have hinv_z : (Real.exp (2 * π * z.im))⁻¹ ≤ Real.exp (-π * z.im) := by
      rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by nlinarith only [Real.pi_pos, z.im_pos])
    refine (inv_anti₀ (Real.exp_pos _) ?_).trans hinv_z
    linarith only [Real.exp_pos (2 * π * τ.im)]
  have hGa_raw : ‖Ga τ z‖ ≤ K_a * S⁻¹ := by
    rw [Ga_eq_cusp_factor τ z hj_ne]; exact hraw _ _ (hNa τ z hτ hz)
  have hGb_raw : ‖Gb τ z‖ ≤ K_b * S⁻¹ := by
    rw [Gb_eq_cusp_factor τ z hj_ne]; exact hraw _ _ (hNb τ z hτ hz)
  have hGa : ‖Ga τ z‖ ≤ K_a * Real.exp (-π * z.im) :=
    hGa_raw.trans (mul_le_mul_of_nonneg_left hinv (by positivity))
  have hGb : ‖Gb τ z‖ ≤ K_b * Real.exp (-π * z.im) :=
    hGb_raw.trans (mul_le_mul_of_nonneg_left hinv (by positivity))
  have hτGb : ‖(τ : ℂ)‖ * ‖Gb τ z‖ ≤ (R + 1) * K_b * Real.exp (-π * z.im) := by
    have hfrac : Real.exp (π * τ.im) * S⁻¹ ≤ Real.exp (-π * z.im) := by
      rw [← div_eq_mul_inv, div_le_iff₀ hS]
      have hprod : Real.exp (-π * z.im) * Real.exp (π * z.im) = 1 := by
        rw [← Real.exp_add]; simp
      have hamgm : Real.exp (π * τ.im) * Real.exp (π * z.im) ≤ S := by
        have ha : Real.exp (π * τ.im) ^ 2 = Real.exp (2 * π * τ.im) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        have hb : Real.exp (π * z.im) ^ 2 = Real.exp (2 * π * z.im) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        nlinarith only [ha, hb, sq_nonneg (Real.exp (π * τ.im) - Real.exp (π * z.im))]
      calc Real.exp (π * τ.im)
          = Real.exp (-π * z.im) * (Real.exp (π * τ.im) * Real.exp (π * z.im)) := by
            rw [mul_left_comm (Real.exp (-π * z.im)), hprod, mul_one]
        _ ≤ Real.exp (-π * z.im) * S := by gcongr
    calc ‖(τ : ℂ)‖ * ‖Gb τ z‖ ≤ ((R + 1) * Real.exp (π * τ.im)) * (K_b * S⁻¹) := by
          gcongr
      _ = (R + 1) * K_b * (Real.exp (π * τ.im) * S⁻¹) := by ring
      _ ≤ (R + 1) * K_b * Real.exp (-π * z.im) := by gcongr
  have hpos_e : 0 < Real.exp (-π * z.im) := Real.exp_pos _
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
    have heq : PhiPlus τ z = APlusKer τ z + (π ^ 2 / 18 : ℂ) * ((τ : ℂ) * Gb τ z) := by
      unfold PhiPlus BPlusKer; ring_nf; rw [Complex.I_sq]; ring
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul (π ^ 2 / 18 : ℂ), norm_mul]
    have hc : ‖(π ^ 2 / 18 : ℂ)‖ = π ^ 2 / 18 := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_ofNat]
    rw [hc]
    calc ‖APlusKer τ z‖ + π ^ 2 / 18 * (‖(τ : ℂ)‖ * ‖Gb τ z‖)
        ≤ (π / 3) * K_a * Real.exp (-π * z.im) +
            π ^ 2 / 18 * ((R + 1) * K_b * Real.exp (-π * z.im)) := by gcongr
      _ = _ := by ring
  have hKa_nn : 0 ≤ (π / 3) * K_a := by positivity
  have hKb_nn : 0 ≤ (π / 18) * K_b := by positivity
  have hKbp_nn : 0 ≤ (π ^ 2 / 18) * (R + 1) * K_b := by positivity
  have hC0_def : C₀ = (π / 3) * K_a + (π / 18) * K_b + (π ^ 2 / 18) * (R + 1) * K_b + 1 := rfl
  refine ⟨?_, ?_, ?_⟩
  · exact hAPlus.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hC0_def, hKb_nn, hKbp_nn]) hpos_e.le)
  · exact hBPlus.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hC0_def, hKa_nn, hKbp_nn]) hpos_e.le)
  · exact hPhiPlus.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hC0_def, hKb_nn]) hpos_e.le)

/-- Plus-sector kernel bounds from the dimension-8 combined denominator bounds (only the
`j`-denominator component is used). -/
theorem kernel_plus_bounds_of_denom_bounds {R c : ℝ} (hR : 0 ≤ R) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ z : ℍ, 1 / 2 ≤ τ.im → 1 / 2 ≤ z.im → |τ.re| ≤ R →
      CKMRVDimEightKernels.DenomLowerBound c τ z →
      ‖APlusKer τ z‖ ≤ C * Real.exp (-π * z.im) ∧
      ‖BPlusKer τ z‖ ≤ C * Real.exp (-π * z.im) ∧
      ‖PhiPlus τ z‖ ≤ C * Real.exp (-π * z.im) := by
  obtain ⟨C, hC, h⟩ := kernel_plus_bounds_of_jInv_bound hR hc
  exact ⟨C, hC, fun τ z hτ hz hre hD => h τ z hτ hz hre hD.1⟩

/-! #### Minus-sector bounds: half-nome jets -/

/-- The half-nome `x(z) = e^{πiz}`, so `q = x²`. -/
def xn (z : ℍ) : ℂ := cexp (π * I * (z : ℂ))

lemma norm_xn (z : ℍ) : ‖xn z‖ = Real.exp (-π * z.im) := by
  simp only [xn, Complex.norm_exp]; congr 1
  have : (π * I * (z : ℂ)) = ((π : ℝ) : ℂ) * (I * (z : ℂ)) := by ring
  rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]; ring

lemma norm_xn_le_quarter {z : ℍ} (hz : 1 / 2 ≤ z.im) : ‖xn z‖ ≤ 1 / 4 := by
  rw [norm_xn]; exact (exp_neg_pi_mul_lt_quarter_of_half_le hz).le

lemma norm_xn_le_one {z : ℍ} (hz : 1 / 2 ≤ z.im) : ‖xn z‖ ≤ 1 :=
  (norm_xn_le_quarter hz).trans (by norm_num)

lemma norm_xn_pos (z : ℍ) : 0 < ‖xn z‖ := by rw [norm_xn]; exact Real.exp_pos _

lemma qn_eq_xn_sq (z : ℍ) : qn z = xn z ^ 2 := by
  unfold qn xn; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma xn_vadd_one (z : ℍ) : xn ((1 : ℝ) +ᵥ z) = -xn z := by
  unfold xn
  rw [UpperHalfPlane.coe_vadd, Complex.ofReal_one, mul_add, mul_one, Complex.exp_add,
    Complex.exp_pi_mul_I]
  ring

/-- `f = a + b x + c x² + O(x³)` uniformly on `{Im z ≥ 1/2}`, with `x = e^{πiz}`. -/
def XJet (f : ℍ → ℂ) (a b c : ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
    ‖f z - a - b * xn z - c * xn z ^ 2‖ ≤ C * ‖xn z‖ ^ 3

namespace XJet

variable {f g : ℍ → ℂ} {a b c a' b' c' : ℂ}

lemma const (k : ℂ) : XJet (fun _ => k) k 0 0 := ⟨0, le_rfl, fun z _ => by simp⟩

lemma id_xn : XJet CKMRVDimTwentyFourKernels.xn 0 1 0 := ⟨0, le_rfl, fun z _ => by simp⟩

lemma congr_abc (h : XJet f a b c) (ha : a = a') (hb : b = b') (hc : c = c') :
    XJet f a' b' c' := ha ▸ hb ▸ hc ▸ h

lemma congr_fun (h : XJet f a b c) (hfg : ∀ z, f z = g z) : XJet g a b c := by
  obtain ⟨C, hC, h⟩ := h; exact ⟨C, hC, fun z hz => hfg z ▸ h z hz⟩

private lemma norm_poly_le {z : ℍ} (hz : 1 / 2 ≤ z.im) (a b c : ℂ) :
    ‖a + b * xn z + c * xn z ^ 2‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  have hx := norm_xn_le_one hz
  have hx2 : ‖xn z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
  refine norm_add₃_le.trans ?_
  rw [norm_mul, norm_mul, norm_pow]
  gcongr
  · exact mul_le_of_le_one_right (norm_nonneg _) hx
  · exact mul_le_of_le_one_right (norm_nonneg _) hx2

lemma bound (h : XJet f a b c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℍ, 1 / 2 ≤ z.im → ‖f z‖ ≤ M := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨‖a‖ + ‖b‖ + ‖c‖ + C, by positivity, fun z hz => ?_⟩
  have hx3 : ‖xn z‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_xn_le_one hz)
  have heq : f z = (f z - a - b * xn z - c * xn z ^ 2) + (a + b * xn z + c * xn z ^ 2) := by
    ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  have h1 := (h z hz).trans (mul_le_of_le_one_right hC hx3)
  linarith [norm_poly_le hz a b c]

/-- A jet with vanishing constant term is `O(x)`. -/
lemma bound_x (h : XJet f 0 b c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℍ, 1 / 2 ≤ z.im → ‖f z‖ ≤ M * ‖xn z‖ := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨‖b‖ + ‖c‖ + C, by positivity, fun z hz => ?_⟩
  have hx := norm_xn_le_one hz
  have hx0 := norm_nonneg (xn z)
  have heq : f z = (f z - 0 - b * xn z - c * xn z ^ 2) + b * xn z + c * xn z ^ 2 := by ring
  rw [heq]
  refine norm_add₃_le.trans ?_
  rw [norm_mul, norm_mul, norm_pow]
  have h1 := h z hz
  have h2 : ‖xn z‖ ^ 3 ≤ ‖xn z‖ := by
    calc ‖xn z‖ ^ 3 = ‖xn z‖ * ‖xn z‖ ^ 2 := by ring
      _ ≤ ‖xn z‖ * 1 := by gcongr; exact pow_le_one₀ hx0 hx
      _ = ‖xn z‖ := mul_one _
  have h3 : ‖xn z‖ ^ 2 ≤ ‖xn z‖ := by nlinarith
  nlinarith [norm_nonneg b, norm_nonneg c]

/-- A jet with vanishing constant and linear terms is `O(x²)`. -/
lemma bound_x2 (h : XJet f 0 0 c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℍ, 1 / 2 ≤ z.im → ‖f z‖ ≤ M * ‖xn z‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨‖c‖ + C, by positivity, fun z hz => ?_⟩
  have hx := norm_xn_le_one hz
  have hx0 := norm_nonneg (xn z)
  have heq : f z = (f z - 0 - 0 * xn z - c * xn z ^ 2) + c * xn z ^ 2 := by ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_pow]
  have h1 := h z hz
  have h2 : ‖xn z‖ ^ 3 ≤ ‖xn z‖ ^ 2 := by
    calc ‖xn z‖ ^ 3 = ‖xn z‖ ^ 2 * ‖xn z‖ := by ring
      _ ≤ ‖xn z‖ ^ 2 * 1 := by gcongr
      _ = _ := mul_one _
  nlinarith [norm_nonneg c]

/-- A vanishing jet is `O(x³)`. -/
lemma bound_x3 (h : XJet f 0 0 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℍ, 1 / 2 ≤ z.im → ‖f z‖ ≤ M * ‖xn z‖ ^ 3 := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun z hz => by simpa using h z hz⟩

lemma add (hf : XJet f a b c) (hg : XJet g a' b' c') :
    XJet (fun z => f z + g z) (a + a') (b + b') (c + c') := by
  obtain ⟨C, hC, hf⟩ := hf; obtain ⟨C', hC', hg⟩ := hg
  refine ⟨C + C', by positivity, fun z hz => ?_⟩
  have heq : f z + g z - (a + a') - (b + b') * xn z - (c + c') * xn z ^ 2 =
      (f z - a - b * xn z - c * xn z ^ 2) + (g z - a' - b' * xn z - c' * xn z ^ 2) := by ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  have := add_le_add (hf z hz) (hg z hz)
  linarith

lemma neg (hf : XJet f a b c) : XJet (fun z => -f z) (-a) (-b) (-c) := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨C, hC, fun z hz => ?_⟩
  have heq : -f z - -a - -b * xn z - -c * xn z ^ 2 = -(f z - a - b * xn z - c * xn z ^ 2) := by
    ring
  rw [heq, norm_neg]; exact hf z hz

lemma sub (hf : XJet f a b c) (hg : XJet g a' b' c') :
    XJet (fun z => f z - g z) (a - a') (b - b') (c - c') :=
  ((hf.add hg.neg).congr_fun fun z => by ring).congr_abc (by ring) (by ring) (by ring)

lemma mul (hf : XJet f a b c) (hg : XJet g a' b' c') :
    XJet (fun z => f z * g z) (a * a') (a * b' + b * a') (a * c' + b * b' + c * a') := by
  obtain ⟨M, hM, hgM⟩ := hg.bound
  obtain ⟨C, hC, hf⟩ := hf; obtain ⟨C', hC', hg⟩ := hg
  refine ⟨C * M + (‖a‖ + ‖b‖ + ‖c‖) * C' + (‖b‖ * ‖c'‖ + ‖c‖ * ‖b'‖ + ‖c‖ * ‖c'‖),
    by positivity, fun z hz => ?_⟩
  have hx := norm_xn_le_one hz
  have hx0 := norm_nonneg (xn z)
  set x := xn z
  have heq : f z * g z - a * a' - (a * b' + b * a') * x - (a * c' + b * b' + c * a') * x ^ 2 =
      (f z - a - b * x - c * x ^ 2) * g z + (a + b * x + c * x ^ 2) *
        (g z - a' - b' * x - c' * x ^ 2) + x ^ 3 * (b * c' + c * b' + c * c' * x) := by ring
  have hr : ‖b * c' + c * b' + c * c' * x‖ ≤ ‖b‖ * ‖c'‖ + ‖c‖ * ‖b'‖ + ‖c‖ * ‖c'‖ := by
    refine norm_add₃_le.trans ?_
    simp only [norm_mul]
    have : ‖c‖ * ‖c'‖ * ‖x‖ ≤ ‖c‖ * ‖c'‖ := mul_le_of_le_one_right (by positivity) hx
    linarith
  rw [heq]
  refine norm_add₃_le.trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_pow]
  have h1 := mul_le_mul (hf z hz) (hgM z hz) (norm_nonneg _) (by positivity)
  have h2 := mul_le_mul (norm_poly_le hz a b c) (hg z hz) (norm_nonneg _) (by positivity)
  have h3 := mul_le_mul_of_nonneg_left hr (pow_nonneg hx0 3)
  nlinarith

lemma sq (hf : XJet f a b c) :
    XJet (fun z => f z ^ 2) (a ^ 2) (2 * a * b) (2 * a * c + b ^ 2) :=
  ((hf.mul hf).congr_fun fun z => by ring).congr_abc (by ring) (by ring) (by ring)

lemma const_mul (hf : XJet f a b c) (k : ℂ) :
    XJet (fun z => k * f z) (k * a) (k * b) (k * c) :=
  (((const k).mul hf).congr_fun fun z => rfl).congr_abc rfl (by ring) (by ring)

lemma of_cuspJet (h : CuspJet f a b) : XJet f a 0 b := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun z hz => ?_⟩
  have hx := norm_xn_le_one hz
  have h1 := h z hz
  rw [qn_eq_xn_sq, norm_pow, ← pow_mul] at h1
  have heq : f z - a - 0 * xn z - b * xn z ^ 2 = f z - a - b * xn z ^ 2 := by ring
  rw [heq]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact pow_le_pow_of_le_one (norm_nonneg _) hx (by norm_num)

/-- A jet established for small `‖x‖`, together with an `O(x)` remainder bound everywhere. -/
lemma of_small {δ C C' : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (hsmall : ∀ z : ℍ, 1 / 2 ≤ z.im → ‖xn z‖ ≤ δ →
      ‖f z - a - b * xn z - c * xn z ^ 2‖ ≤ C * ‖xn z‖ ^ 3)
    (hall : ∀ z : ℍ, 1 / 2 ≤ z.im → ‖f z - a - b * xn z - c * xn z ^ 2‖ ≤ C' * ‖xn z‖) :
    XJet f a b c := by
  refine ⟨C + C' / δ ^ 2, by positivity, fun z hz => ?_⟩
  have hx0 := norm_xn_pos z
  rcases le_or_gt ‖xn z‖ δ with h | h
  · exact (hsmall z hz h).trans (by gcongr; linarith [div_nonneg hC' (sq_nonneg δ)])
  · refine (hall z hz).trans ?_
    have hd : C' * ‖xn z‖ ≤ C' / δ ^ 2 * ‖xn z‖ ^ 3 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have : δ ^ 2 ≤ ‖xn z‖ ^ 2 := by gcongr
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hC' hx0.le)]
    nlinarith [pow_pos hx0 3]

end XJet

/-! #### Jets of the theta constants and of `L_S` -/

lemma xJet_theta3 : XJet theta3 1 2 0 := by
  refine ⟨1, zero_le_one, fun z hz => ?_⟩
  set a := Real.exp (-π * z.im) with ha_def
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_lt : a < 1 / 4 := exp_neg_pi_mul_lt_quarter_of_half_le hz
  have hsum := hasSum_nat_jacobiTheta z.2
  set F : ℕ → ℂ := fun n => cexp (π * I * ((n : ℂ) + 1) ^ 2 * (z : ℂ)) with hF
  have hF0 : F 0 = xn z := by simp [hF, xn]
  have hle : ∀ n : ℕ, ‖F (n + 1)‖ ≤ a ^ (n + 4) := by
    intro n
    simp only [hF, Complex.norm_exp, ha_def, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hre : (π * I * (((n + 1 : ℕ) : ℂ) + 1) ^ 2 * (z : ℂ)).re =
        -π * ((n : ℝ) + 2) ^ 2 * z.im := by
      have : (π * I * (((n + 1 : ℕ) : ℂ) + 1) ^ 2 * (z : ℂ)) =
          ((π * ((n : ℝ) + 2) ^ 2 : ℝ) : ℂ) * (I * (z : ℂ)) := by push_cast; ring
      rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]; ring
    rw [hre]
    have hpi : 0 < π * z.im := mul_pos Real.pi_pos z.im_pos
    have hsq : (n : ℝ) + 4 ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
    push_cast; nlinarith
  have hgeom : Summable fun n : ℕ => a ^ (n + 4) :=
    (summable_nat_add_iff 4).mpr (summable_geometric_of_lt_one ha_pos.le (by linarith))
  have hns : Summable fun n : ℕ => ‖F (n + 1)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hgeom
  have hsplit := hsum.summable.tsum_eq_zero_add
  rw [hsum.tsum_eq, hF0] at hsplit
  have heq : theta3 z - 1 - 2 * xn z - 0 * xn z ^ 2 = 2 * ∑' n : ℕ, F (n + 1) := by
    change jacobiTheta (z : ℂ) - 1 - 2 * xn z - 0 * xn z ^ 2 = _
    linear_combination 2 * hsplit
  rw [heq, norm_mul, Complex.norm_ofNat, norm_xn, ← ha_def]
  have hts := (norm_tsum_le_tsum_norm hns).trans (hns.tsum_le_tsum hle hgeom)
  have hval : ∑' n : ℕ, a ^ (n + 4) = a ^ 4 / (1 - a) := by
    simp_rw [pow_add, tsum_mul_right, tsum_geometric_of_lt_one ha_pos.le (by linarith)]
    ring
  rw [hval] at hts
  have hdiv : a ^ 4 / (1 - a) ≤ a ^ 3 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 < a ^ 3 := by positivity
    nlinarith
  linarith

lemma xJet_theta4 : XJet theta4 1 (-2) 0 := by
  obtain ⟨C, hC, h⟩ := xJet_theta3
  refine ⟨C, hC, fun z hz => ?_⟩
  have hz' : 1 / 2 ≤ ((1 : ℝ) +ᵥ z).im := by simpa [UpperHalfPlane.vadd_im] using hz
  have := h _ hz'
  rw [theta3_vadd_one, xn_vadd_one, norm_neg] at this
  convert this using 2; ring

lemma xJet_theta2_pow_four : XJet (fun z => theta2 z ^ 4) 0 16 0 := by
  refine ⟨16 * 15 * 2, by norm_num, fun z hz => ?_⟩
  set e := theta2 z / (2 * cexp (π * I * (z : ℂ) / 4)) - 1
  have he := norm_theta2_div_two_exp_sub_one_le_of_half_le hz
  have hx := norm_xn_le_quarter hz
  have hq : Real.exp (-2 * π * z.im) = ‖xn z‖ ^ 2 := by
    rw [norm_xn, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hq] at he
  have hc : cexp (π * I * (z : ℂ) / 4) ≠ 0 := Complex.exp_ne_zero _
  have hth : theta2 z = 2 * cexp (π * I * (z : ℂ) / 4) * (1 + e) := by
    simp only [e]; field_simp; ring
  have h4 : cexp (π * I * (z : ℂ) / 4) ^ 4 = xn z := by
    rw [← Complex.exp_nat_mul]; unfold xn; congr 1; push_cast; ring
  have heq : theta2 z ^ 4 - 0 - 16 * xn z - 0 * xn z ^ 2 =
      16 * xn z * (e * (4 + 6 * e + 4 * e ^ 2 + e ^ 3)) := by
    rw [hth, mul_pow, mul_pow, h4]; ring
  have hx0 := norm_nonneg (xn z)
  have he1 : ‖e‖ ≤ 1 / 8 := by nlinarith
  have hpoly : ‖4 + 6 * e + 4 * e ^ 2 + e ^ 3‖ ≤ 15 := by
    have h1 : ‖4 + 6 * e + 4 * e ^ 2 + e ^ 3‖ ≤ 4 + 6 * ‖e‖ + 4 * ‖e‖ ^ 2 + ‖e‖ ^ 3 := by
      refine (norm_add_le _ _).trans ?_
      refine add_le_add ((norm_add₃_le).trans ?_) (by rw [norm_pow])
      simp only [norm_mul, norm_pow, Complex.norm_ofNat, le_refl]
    have h0 := norm_nonneg e
    nlinarith
  rw [heq, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  have := mul_le_mul he hpoly (norm_nonneg _) (by positivity)
  nlinarith

lemma xJet_E₄ : XJet E₄ 1 0 240 := XJet.of_cuspJet cuspJet_E₄
lemma xJet_E₆ : XJet E₆ 1 0 (-504) := XJet.of_cuspJet cuspJet_E₆
lemma xJet_disc : XJet ModularForm.discriminant 0 0 1 := XJet.of_cuspJet cuspJet_disc

lemma xJet_theta3_pow_four : XJet (fun z => theta3 z ^ 4) 1 8 24 :=
  ((xJet_theta3.sq.sq).congr_fun fun z => by ring).congr_abc (by norm_num) (by norm_num)
    (by norm_num)

lemma xJet_theta4_pow_four : XJet (fun z => theta4 z ^ 4) 1 (-8) 24 :=
  ((xJet_theta4.sq.sq).congr_fun fun z => by ring).congr_abc (by norm_num) (by norm_num)
    (by norm_num)

lemma xJet_lambda : XJet lambda 0 16 (-128) := by
  have hN : XJet (fun z => theta2 z ^ 4 - (16 * xn z - 128 * xn z ^ 2) * theta3 z ^ 4) 0 0 0 :=
    (xJet_theta2_pow_four.sub (((XJet.id_xn.const_mul 16).sub
      (XJet.id_xn.sq.const_mul 128)).mul xJet_theta3_pow_four)).congr_abc
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C, hC, h⟩ := hN
  refine ⟨256 * C, by positivity, fun z hz => ?_⟩
  have hb := (norm_theta3_bounds_of_half_le hz).1
  have h3 : theta3 z ^ 4 ≠ 0 := pow_ne_zero _ (norm_pos_iff.mp (by linarith))
  have h4 : (1 / 4 : ℝ) ^ 4 ≤ ‖theta3 z ^ 4‖ := by rw [norm_pow]; gcongr
  have heq : lambda z - 0 - 16 * xn z - -128 * xn z ^ 2 =
      (theta2 z ^ 4 - (16 * xn z - 128 * xn z ^ 2) * theta3 z ^ 4 - 0 - 0 * xn z -
        0 * xn z ^ 2) / theta3 z ^ 4 := by
    have h3' : theta3 z ≠ 0 := fun h0 => h3 (by rw [h0]; ring)
    unfold lambda; field_simp; ring
  rw [heq, norm_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) h4)]
  have := h z hz
  have hx3 := pow_nonneg (norm_nonneg (xn z)) 3
  have := mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 256) hC) hx3)
  simp only at *
  nlinarith

private lemma logTaylor_three (w : ℂ) : Complex.logTaylor 3 w = w - w ^ 2 / 2 := by
  simp [Complex.logTaylor, Finset.sum_range_succ]; ring

lemma xJet_L_S : XJet L_S 0 (-16) 0 := by
  have hQ : XJet (fun z => -lambda z - lambda z ^ 2 / 2) 0 (-16) 0 :=
    ((xJet_lambda.neg.sub (xJet_lambda.sq.const_mul (1 / 2))).congr_fun fun z => by ring)
      |>.congr_abc (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨M, hM, hlam⟩ := xJet_lambda.bound_x
  have hR : XJet (fun z => L_S z - (-lambda z - lambda z ^ 2 / 2)) 0 0 0 := by
    refine XJet.of_small (δ := min (1 / (2 * (M + 1))) (1 / 81)) (C := M ^ 3)
      (C' := 81 + M + M ^ 2) (by positivity) (by positivity) (by positivity) ?_ ?_
    · intro z hz hδ
      have hx0 := norm_nonneg (xn z)
      have hl := hlam z hz
      have hl2 : ‖lambda z‖ ≤ 1 / 2 := by
        have h1 : ‖xn z‖ ≤ 1 / (2 * (M + 1)) := hδ.trans (min_le_left _ _)
        have h2 : M * ‖xn z‖ ≤ (M + 1) * (1 / (2 * (M + 1))) := by
          gcongr; linarith
        have h3 : (M + 1) * (1 / (2 * (M + 1))) = 1 / 2 := by field_simp
        linarith
      have hLS : ‖L_S z‖ ≤ 1 := by
        have h1 := norm_L_S_le_of_half_le hz
        rw [← norm_xn] at h1
        have h2 : ‖xn z‖ ≤ 1 / 81 := hδ.trans (min_le_right _ _)
        linarith
      have him := Complex.abs_im_le_norm (L_S z)
      have hlog : Complex.log (1 + -lambda z) = L_S z := by
        rw [← sub_eq_add_neg, ← cexp_L_S]
        exact Complex.log_exp (by linarith [abs_le.mp (him.trans hLS), Real.two_le_pi])
          (by linarith [abs_le.mp (him.trans hLS), Real.two_le_pi])
      have hw : ‖-lambda z‖ < 1 := by rw [norm_neg]; linarith
      have ht := Complex.norm_log_sub_logTaylor_le 2 hw
      rw [hlog, logTaylor_three, norm_neg] at ht
      have heq : L_S z - (-lambda z - lambda z ^ 2 / 2) - 0 - 0 * xn z - 0 * xn z ^ 2 =
          L_S z - (-lambda z - (-lambda z) ^ 2 / 2) := by ring
      rw [heq]
      refine ht.trans ?_
      have hinv : (1 - ‖lambda z‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have hl0 := norm_nonneg (lambda z)
      have hl3 : ‖lambda z‖ ^ 3 ≤ (M * ‖xn z‖) ^ 3 := by gcongr
      calc ‖lambda z‖ ^ (2 + 1) * (1 - ‖lambda z‖)⁻¹ / (((2 : ℕ) : ℝ) + 1)
          ≤ ‖lambda z‖ ^ 3 * 2 / 3 := by
            norm_num; gcongr
        _ ≤ M ^ 3 * ‖xn z‖ ^ 3 := by rw [mul_pow] at hl3; nlinarith [pow_nonneg hl0 3]
    · intro z hz
      have hx0 := norm_nonneg (xn z)
      have hx := norm_xn_le_one hz
      have hl := hlam z hz
      have hLS := norm_L_S_le_of_half_le hz
      rw [← norm_xn] at hLS
      have heq : L_S z - (-lambda z - lambda z ^ 2 / 2) - 0 - 0 * xn z - 0 * xn z ^ 2 =
          L_S z + lambda z + lambda z ^ 2 / 2 := by ring
      rw [heq]
      refine (norm_add₃_le).trans ?_
      rw [norm_div, norm_pow, Complex.norm_ofNat]
      have hl2 : ‖lambda z‖ ^ 2 ≤ (M * ‖xn z‖) ^ 2 := by gcongr
      have hxx : ‖xn z‖ ^ 2 ≤ ‖xn z‖ := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hxx (sq_nonneg M)]
  exact ((hR.add hQ).congr_fun fun z => by ring).congr_abc (by norm_num) (by norm_num)
    (by norm_num)

/-! #### Minus-sector cusp factorization -/

lemma norm_div_disc_pow_le {f : ℍ → ℂ} {K : ℝ} (hK : 0 ≤ K) (k n : ℕ) {z : ℍ}
    (hz : 1 / 2 ≤ z.im) (hf : ‖f z‖ ≤ K * ‖xn z‖ ^ (n + 2 * k)) :
    ‖f z / ModularForm.discriminant z ^ k‖ ≤ K * (2 ^ 40) ^ k * ‖xn z‖ ^ n := by
  have hx0 := norm_xn_pos z
  have hd : (1 / (2 : ℝ) ^ 40) * ‖xn z‖ ^ 2 ≤ ‖ModularForm.discriminant z‖ := by
    have := norm_disc_ge z hz; rwa [qn_eq_xn_sq, norm_pow] at this
  have hdk : ((1 / (2 : ℝ) ^ 40) * ‖xn z‖ ^ 2) ^ k ≤ ‖ModularForm.discriminant z ^ k‖ := by
    rw [norm_pow]; gcongr
  rw [norm_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) hdk)]
  calc ‖f z‖ ≤ K * ‖xn z‖ ^ (n + 2 * k) := hf
    _ = K * (2 ^ 40) ^ k * ‖xn z‖ ^ n * ((1 / (2 : ℝ) ^ 40) * ‖xn z‖ ^ 2) ^ k := by
        have h1 : ((2 : ℝ) ^ 40) ^ k * (1 / 2 ^ 40) ^ k = 1 := by rw [← mul_pow]; norm_num
        rw [mul_pow, pow_add, pow_mul]
        linear_combination (-(K * ‖xn z‖ ^ n * (‖xn z‖ ^ 2) ^ k)) * h1
    _ ≤ _ := by gcongr

/-- `w`-side factor `(2 j(w) b₁(w) + b₂(w)) / Δ(w)` of the minus-sector numerator. -/
def mGam (w : ℍ) : ℂ := (2 * jInv w * mb1 w + mb2 w) / ModularForm.discriminant w

/-- `w`-side factor `(j(w) b₁(w) - b₀(w)) / Δ(w)` of the minus-sector numerator. -/
def mY (w : ℍ) : ℂ := (jInv w * mb1 w - mb0 w) / ModularForm.discriminant w

/-- `τ`-side factor `r₄ E₄² - r₂ E₄E₆`. -/
def mP (r2 r4 : ℂ) (τ : ℍ) : ℂ := r4 * E₄ τ ^ 2 - r2 * (E₄ τ * E₆ τ)

/-- `τ`-side factor `-3 j(τ) P + N r₄ E₄² - 2N c Δ(τ) j(τ)`. -/
def mX (c r2 r4 : ℂ) (τ : ℍ) : ℂ :=
  -3 * jInv τ * mP r2 r4 τ + 1728 * r4 * E₄ τ ^ 2 -
    2 * 1728 * c * ModularForm.discriminant τ * jInv τ

/-- Cusp factorization of the minus-sector bilinear form. -/
theorem minusForm_eq_cusp (c r2 r4 : ℂ) {τ w : ℍ} (hne : jInv τ ≠ jInv w) :
    minusForm c r2 r4 (mb0 w) (mb1 w) (mb2 w) τ w =
      -I / (1728 * π) * ((mGam w * mP r2 r4 τ + mb1 w / ModularForm.discriminant w *
        mX c r2 r4 τ + 2 * 1728 * c * ModularForm.discriminant τ * mY w) /
          (jInv τ - jInv w)) := by
  have hd := ModularForm.discriminant_ne_zero w
  have hu : jInv τ - jInv w ≠ 0 := sub_ne_zero.mpr hne
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold minusForm mGam mY mX mP
  field_simp
  ring

lemma bound_div_disc_of_le {f g : ℍ → ℂ} {C : ℝ} (hC : 0 ≤ C) (j e k n : ℕ)
    (he : j + e = n + 2 * k) (hf : ∀ z : ℍ, 1 / 2 ≤ z.im → ‖f z‖ ≤ C * ‖xn z‖ ^ e)
    (hg : ∀ z, g z = f z / ModularForm.discriminant z ^ k) :
    ∀ z : ℍ, 1 / 2 ≤ z.im → ‖xn z‖ ^ j * ‖g z‖ ≤ C * (2 ^ 40) ^ k * ‖xn z‖ ^ n := by
  intro z hz
  have h := norm_div_disc_pow_le (f := fun z => xn z ^ j * f z) hC k n hz (by
    simp only [norm_mul, norm_pow]
    rw [← he, pow_add]
    have := hf z hz
    have hx := pow_nonneg (norm_nonneg (xn z)) j
    nlinarith)
  rw [hg, ← norm_pow, ← norm_mul, mul_div_assoc']
  exact h

/-- The jet numerator of `mGam`. -/
def mGamNum (w : ℍ) : ℂ :=
  -2 * E₄ w ^ 3 * theta2 w ^ 4 + E₄ w * E₆ w * ((theta3 w ^ 4) ^ 2 - (theta4 w ^ 4) ^ 2)

/-- The jet numerator of `mY`. -/
def mYNum (w : ℍ) : ℂ := -(E₄ w ^ 3 * theta2 w ^ 4) - E₄ w ^ 2 * E₆ w * L_S w

lemma xJet_E₄_cube : XJet (fun z => E₄ z ^ 3) 1 0 720 :=
  ((xJet_E₄.sq.mul xJet_E₄).congr_fun fun z => by ring).congr_abc (by norm_num) (by norm_num)
    (by norm_num)

lemma xJet_mGamNum : XJet mGamNum 0 0 0 :=
  ((((xJet_E₄_cube.mul xJet_theta2_pow_four).const_mul (-2)).add
    ((xJet_E₄.mul xJet_E₆).mul (xJet_theta3_pow_four.sq.sub xJet_theta4_pow_four.sq))).congr_fun
      fun z => by unfold mGamNum; ring).congr_abc (by norm_num) (by norm_num) (by norm_num)

lemma xJet_mYNum : XJet mYNum 0 0 0 :=
  (((xJet_E₄_cube.mul xJet_theta2_pow_four).neg.sub
    ((xJet_E₄.sq.mul xJet_E₆).mul xJet_L_S)).congr_fun
      fun z => by unfold mYNum; ring).congr_abc (by norm_num) (by norm_num) (by norm_num)

lemma mGam_eq (w : ℍ) : mGam w = mGamNum w / ModularForm.discriminant w ^ 2 := by
  have hd := ModularForm.discriminant_ne_zero w
  unfold mGam mGamNum jInv mb1 mb2; field_simp

lemma mY_eq (w : ℍ) : mY w = mYNum w / ModularForm.discriminant w ^ 2 := by
  have hd := ModularForm.discriminant_ne_zero w
  unfold mY mYNum jInv mb1 mb0; field_simp

/-- The three `w`-side factors grow at most like `e^{π Im w}`. -/
theorem exists_bound_minus_w_factors :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℍ, 1 / 2 ≤ w.im →
      ‖xn w‖ * ‖mGam w‖ ≤ M ∧ ‖xn w‖ * ‖mY w‖ ≤ M ∧
        ‖xn w‖ * ‖mb1 w / ModularForm.discriminant w‖ ≤ M := by
  obtain ⟨C1, hC1, h1⟩ := xJet_mGamNum.bound_x3
  obtain ⟨C2, hC2, h2⟩ := xJet_mYNum.bound_x3
  obtain ⟨C3, hC3, h3⟩ :=
    (xJet_theta2_pow_four.neg.congr_abc (a' := 0) (by norm_num) rfl rfl).bound_x
  have g1 := bound_div_disc_of_le hC1 1 3 2 0 (by norm_num) h1 mGam_eq
  have g2 := bound_div_disc_of_le hC2 1 3 2 0 (by norm_num) h2 mY_eq
  have g3 := bound_div_disc_of_le (f := fun w => -theta2 w ^ 4)
    (g := fun w => mb1 w / ModularForm.discriminant w) hC3 1 1 1 0 (by norm_num)
    (fun z hz => by simpa using h3 z hz) (fun w => by unfold mb1; ring)
  refine ⟨C1 * (2 ^ 40) ^ 2 + C2 * (2 ^ 40) ^ 2 + C3 * (2 ^ 40) ^ 1, by positivity,
    fun w hw => ?_⟩
  have e1 := g1 w hw; have e2 := g2 w hw; have e3 := g3 w hw
  simp only [pow_one, pow_zero, mul_one] at e1 e2 e3
  refine ⟨by nlinarith [norm_nonneg (mGam w)], by nlinarith, by nlinarith⟩

/-- `θ₃⁸ + θ₂⁸ - 2θ₄⁸`, the `L_S`-coefficient of `ψ₄`. -/
def mQ4 (τ : ℍ) : ℂ := (theta3 τ ^ 4) ^ 2 + (theta2 τ ^ 4) ^ 2 - 2 * (theta4 τ ^ 4) ^ 2

/-- `L`-part of the `τ`-factor `P`: `ψ₄ᴮ E₄² - ψ₂ᴮ E₄E₆` (vanishes to order `q`). -/
def mPell (τ : ℍ) : ℂ := mP (psi2B τ) (psi4B τ) τ

/-- `L_S`-part of the `τ`-factor `P`: `Q₄ E₄² + (θ₃⁴ + θ₂⁴) E₄E₆`. -/
def mPls (τ : ℍ) : ℂ := mQ4 τ * E₄ τ ^ 2 + (theta3 τ ^ 4 + theta2 τ ^ 4) * (E₄ τ * E₆ τ)

/-- `L(τ) - πiτ`. -/
def ellT (τ : ℍ) : ℂ := L τ - π * I * (τ : ℂ)

lemma psi2A_eq (τ : ℍ) :
    psi2A τ = psi2B τ * ellT τ - (theta3 τ ^ 4 + theta2 τ ^ 4) * L_S τ := by
  unfold psi2A psi2 psi2B ellT; ring

lemma psi4A_eq (τ : ℍ) : psi4A τ = psi4B τ * ellT τ + mQ4 τ * L_S τ := by
  unfold psi4A psi4 psi4B ellT mQ4; ring

lemma mP_A_eq (τ : ℍ) :
    mP (psi2A τ) (psi4A τ) τ = ellT τ * mPell τ + L_S τ * mPls τ := by
  rw [psi2A_eq, psi4A_eq]; unfold mPell mPls mP; ring

lemma mX_A_eq (τ : ℍ) :
    mX 1 (psi2A τ) (psi4A τ) τ =
      -3 * (ellT τ * (jInv τ * mPell τ) + L_S τ * (jInv τ * mPls τ)) +
        1728 * psi4A τ * E₄ τ ^ 2 - 2 * 1728 * E₄ τ ^ 3 := by
  have hd := ModularForm.discriminant_ne_zero τ
  have hj : ModularForm.discriminant τ * jInv τ = E₄ τ ^ 3 := by unfold jInv; field_simp
  unfold mX; rw [mP_A_eq, mul_assoc (2 * 1728 * 1 : ℂ), hj]; ring

/-- The jet numerator `Δ · mX` of the `B`-row. -/
def mXBNum (τ : ℍ) : ℂ :=
  -3 * (E₄ τ ^ 3 * mPell τ) + 1728 * (ModularForm.discriminant τ * (psi4B τ * E₄ τ ^ 2))

lemma mX_B_eq (τ : ℍ) :
    mX 0 (psi2B τ) (psi4B τ) τ = mXBNum τ / ModularForm.discriminant τ ^ 1 := by
  have hd := ModularForm.discriminant_ne_zero τ
  unfold mX mXBNum mPell jInv; field_simp; ring

lemma xJet_psi4B : XJet psi4B 2 0 (-288) :=
  (((xJet_theta3_pow_four.sq.add xJet_theta4_pow_four.sq).sub
    (xJet_theta2_pow_four.sq.const_mul 2)).congr_fun fun z => by unfold psi4B; ring).congr_abc
      (by norm_num) (by norm_num) (by norm_num)

lemma xJet_psi2B : XJet psi2B 2 0 48 :=
  ((xJet_theta3_pow_four.add xJet_theta4_pow_four).congr_fun fun z => by unfold psi2B; ring)
    |>.congr_abc (by norm_num) (by norm_num) (by norm_num)

lemma xJet_mQ4 : XJet mQ4 (-1) 48 144 :=
  (((xJet_theta3_pow_four.sq.add xJet_theta2_pow_four.sq).sub
    (xJet_theta4_pow_four.sq.const_mul 2)).congr_fun fun z => by unfold mQ4; ring).congr_abc
      (by norm_num) (by norm_num) (by norm_num)

lemma xJet_mPell : XJet mPell 0 0 1152 :=
  (((xJet_psi4B.mul xJet_E₄.sq).sub (xJet_psi2B.mul (xJet_E₄.mul xJet_E₆))).congr_fun
    fun z => by unfold mPell mP; ring).congr_abc (by norm_num) (by norm_num) (by norm_num)

lemma xJet_mPls : XJet mPls 0 72 (-576) :=
  (((xJet_mQ4.mul xJet_E₄.sq).add ((xJet_theta3_pow_four.add xJet_theta2_pow_four).mul
    (xJet_E₄.mul xJet_E₆))).congr_fun fun z => by unfold mPls; ring).congr_abc
      (by norm_num) (by norm_num) (by norm_num)

lemma xJet_mXBNum : XJet mXBNum 0 0 0 :=
  ((((xJet_E₄_cube.mul xJet_mPell).const_mul (-3)).add
    ((xJet_disc.mul (xJet_psi4B.mul xJet_E₄.sq)).const_mul 1728)).congr_fun
      fun z => by unfold mXBNum; ring).congr_abc (by norm_num) (by norm_num) (by norm_num)

/-- The `τ`-side factors: bounded in the `A`-row, `O(e^{-π Im τ})` in the `B`-row. -/
theorem exists_bound_minus_tau_factors :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℍ, 1 / 2 ≤ τ.im →
      ‖mP (psi2A τ) (psi4A τ) τ‖ ≤ M ∧ ‖mX 1 (psi2A τ) (psi4A τ) τ‖ ≤ M ∧
        ‖mP (psi2B τ) (psi4B τ) τ‖ ≤ M * ‖xn τ‖ ∧
          ‖mX 0 (psi2B τ) (psi4B τ) τ‖ ≤ M * ‖xn τ‖ := by
  obtain ⟨Cl, hCl, hl⟩ := exists_bound_L_sub_pi_I_mul_of_half_le
  obtain ⟨P1, hP1, hp1⟩ := xJet_mPell.bound_x2
  obtain ⟨P2, hP2, hp2⟩ := xJet_mPls.bound
  obtain ⟨Q1, hQ1, hq1⟩ := xJet_psi4B.bound
  obtain ⟨Q2, hQ2, hq2⟩ := xJet_mQ4.bound
  obtain ⟨E1, hE1, he1⟩ := xJet_E₄.sq.bound
  obtain ⟨E3, hE3, he3⟩ := xJet_E₄_cube.bound
  obtain ⟨C1, hC1, h1⟩ := ((xJet_E₄_cube.mul xJet_mPell).congr_abc (b' := 0) (by norm_num)
    (by norm_num) rfl).bound_x2
  obtain ⟨C2, hC2, h2⟩ := ((xJet_E₄_cube.mul xJet_mPls).congr_abc (a' := 0) (by norm_num) rfl
    rfl).bound_x
  obtain ⟨C3, hC3, h3⟩ := xJet_mXBNum.bound_x3
  have g1 := bound_div_disc_of_le (f := fun τ => E₄ τ ^ 3 * mPell τ)
    (g := fun τ => jInv τ * mPell τ) hC1 0 2 1 0 (by norm_num)
    h1 (fun τ => by unfold jInv; ring)
  have g2 := bound_div_disc_of_le (f := fun τ => E₄ τ ^ 3 * mPls τ)
    (g := fun τ => jInv τ * mPls τ) hC2 1 1 1 0 (by norm_num)
    (fun z hz => by simpa using h2 z hz) (fun τ => by unfold jInv; ring)
  have g3 := bound_div_disc_of_le hC3 0 3 1 1 (by norm_num) h3 mX_B_eq
  set K1 := C1 * (2 ^ 40) ^ 1
  set K2 := C2 * (2 ^ 40) ^ 1
  set K3 := C3 * (2 ^ 40) ^ 1
  set Mpsi := Q1 * Cl + Q2 * 81
  refine ⟨Cl * P1 + 81 * P2 + 3 * (Cl * K1 + 81 * K2) + 1728 * Mpsi * E1 + 3456 * E3 + P1 + K3,
    by positivity, fun τ hτ => ?_⟩
  have hx0 := norm_nonneg (xn τ)
  have hx1 := norm_xn_le_one hτ
  have hLS : ‖L_S τ‖ ≤ 81 * ‖xn τ‖ := by
    have := norm_L_S_le_of_half_le hτ; rwa [← norm_xn] at this
  have hLS1 : ‖L_S τ‖ ≤ 81 :=
    hLS.trans (by linarith [mul_le_mul_of_nonneg_left hx1 (by norm_num : (0 : ℝ) ≤ 81)])
  have hell : ‖ellT τ‖ ≤ Cl := hl τ hτ
  have hx2 : ‖xn τ‖ ^ 2 ≤ ‖xn τ‖ := by
    rw [sq]; exact mul_le_of_le_one_right hx0 hx1
  have hpell : ‖mPell τ‖ ≤ P1 * ‖xn τ‖ :=
    (hp1 τ hτ).trans (mul_le_mul_of_nonneg_left hx2 hP1)
  have hpell1 : ‖mPell τ‖ ≤ P1 := hpell.trans (mul_le_of_le_one_right hP1 hx1)
  have e1 : ‖jInv τ * mPell τ‖ ≤ K1 := by simpa using g1 τ hτ
  have e2 : ‖xn τ‖ * ‖jInv τ * mPls τ‖ ≤ K2 := by simpa using g2 τ hτ
  have e3 : ‖mX 0 (psi2B τ) (psi4B τ) τ‖ ≤ K3 * ‖xn τ‖ := by simpa using g3 τ hτ
  have hpsi : ‖psi4A τ‖ ≤ Mpsi := by
    rw [psi4A_eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul (hq1 τ hτ) hell (norm_nonneg _) hQ1)
      (mul_le_mul (hq2 τ hτ) hLS1 (norm_nonneg _) hQ2)
  have hP : ‖mP (psi2A τ) (psi4A τ) τ‖ ≤ Cl * P1 + 81 * P2 := by
    rw [mP_A_eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul hell hpell1 (norm_nonneg _) hCl.le)
      (mul_le_mul hLS1 (hp2 τ hτ) (norm_nonneg _) (by norm_num))
  have hX : ‖mX 1 (psi2A τ) (psi4A τ) τ‖ ≤
      3 * (Cl * K1 + 81 * K2) + 1728 * Mpsi * E1 + 3456 * E3 := by
    rw [mX_A_eq]
    have t1 : ‖ellT τ * (jInv τ * mPell τ)‖ ≤ Cl * K1 := by
      rw [norm_mul]; exact mul_le_mul hell e1 (norm_nonneg _) hCl.le
    have t2 : ‖L_S τ * (jInv τ * mPls τ)‖ ≤ 81 * K2 := by
      rw [norm_mul]
      calc ‖L_S τ‖ * ‖jInv τ * mPls τ‖ ≤ 81 * ‖xn τ‖ * ‖jInv τ * mPls τ‖ := by gcongr
        _ = 81 * (‖xn τ‖ * ‖jInv τ * mPls τ‖) := by ring
        _ ≤ 81 * K2 := by gcongr
    have t3 : ‖1728 * psi4A τ * E₄ τ ^ 2‖ ≤ 1728 * Mpsi * E1 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      have := he1 τ hτ
      gcongr
    have t4 : ‖2 * 1728 * E₄ τ ^ 3‖ ≤ 3456 * E3 := by
      rw [norm_mul, show (2 * 1728 : ℂ) = 3456 by norm_num, Complex.norm_ofNat]
      have := he3 τ hτ; linarith
    have t0 : ‖-3 * (ellT τ * (jInv τ * mPell τ) + L_S τ * (jInv τ * mPls τ))‖ ≤
        3 * (Cl * K1 + 81 * K2) := by
      rw [norm_mul, norm_neg, Complex.norm_ofNat]
      have := norm_add_le (ellT τ * (jInv τ * mPell τ)) (L_S τ * (jInv τ * mPls τ))
      linarith
    have tA := norm_add_le (-3 * (ellT τ * (jInv τ * mPell τ) + L_S τ * (jInv τ * mPls τ)))
      (1728 * psi4A τ * E₄ τ ^ 2)
    exact (norm_sub_le _ _).trans (by linarith)
  have hK1 : 0 ≤ Cl * K1 + 81 * K2 := by positivity
  have p1 : 0 ≤ 1728 * Mpsi * E1 := by positivity
  have p2 : 0 ≤ 3456 * E3 := by positivity
  have p3 : 0 ≤ Cl * P1 + 81 * P2 := by positivity
  have hK3 : 0 ≤ K3 := by positivity
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · have : ‖mP (psi2B τ) (psi4B τ) τ‖ = ‖mPell τ‖ := rfl
    rw [this]; refine hpell.trans (mul_le_mul_of_nonneg_right ?_ hx0)
    linarith
  · refine e3.trans (mul_le_mul_of_nonneg_right ?_ hx0)
    linarith

private lemma norm_div_le_of_xn_bound {N u : ℂ} {K c : ℝ} {z : ℍ} (hc : 0 < c)
    (hN : ‖N‖ * ‖xn z‖ ≤ K) (hu : c * Real.exp (2 * π * z.im) ≤ ‖u‖) :
    ‖N / u‖ ≤ K / c * Real.exp (-π * z.im) := by
  have he : 0 < Real.exp (2 * π * z.im) := Real.exp_pos _
  have hu0 : 0 < ‖u‖ := lt_of_lt_of_le (by positivity) hu
  have hK : 0 ≤ K := le_trans (by positivity) hN
  rw [norm_xn] at hN
  have hN' : ‖N‖ ≤ K * Real.exp (π * z.im) := by
    have h1 : Real.exp (-π * z.im) * Real.exp (π * z.im) = 1 := by
      rw [← Real.exp_add]; simp
    calc ‖N‖ = ‖N‖ * Real.exp (-π * z.im) * Real.exp (π * z.im) := by
          rw [mul_assoc, h1, mul_one]
      _ ≤ K * Real.exp (π * z.im) := by gcongr
  rw [norm_div, div_le_iff₀ hu0]
  have h2 : Real.exp (π * z.im) = Real.exp (-π * z.im) * Real.exp (2 * π * z.im) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖N‖ ≤ K * Real.exp (π * z.im) := hN'
    _ = K / c * Real.exp (-π * z.im) * (c * Real.exp (2 * π * z.im)) := by
        rw [h2]; field_simp
    _ ≤ K / c * Real.exp (-π * z.im) * ‖u‖ := by gcongr

/-- Minus-sector bounds from the `j`-denominator bound alone. -/
theorem kernel_minus_bounds_of_jInv_bound {R c : ℝ} (hR : 0 ≤ R) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ z : ℍ, 1 / 2 ≤ τ.im → 1 / 2 ≤ z.im → |τ.re| ≤ R →
      c * (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im)) ≤ ‖jInv τ - jInv z‖ →
      ‖AMinusKer τ z‖ ≤ C * Real.exp (-π * z.im) ∧
      ‖BMinusKer τ z‖ ≤ C * Real.exp (-π * z.im) ∧
      ‖PhiMinus τ z‖ ≤ C * Real.exp (-π * z.im) := by
  obtain ⟨Mt, hMt, ht⟩ := exists_bound_minus_tau_factors
  obtain ⟨Mw, hMw, hw⟩ := exists_bound_minus_w_factors
  obtain ⟨D, hD, hDb⟩ := xJet_disc.bound
  set KA := Mw * Mt + Mw * Mt + 3456 * D * Mw
  set KB := Mw * Mt + Mw * Mt
  set k := 1 / (1728 * π)
  have hk : ‖-I / (1728 * π : ℂ)‖ = k := by
    rw [norm_div, norm_neg, Complex.norm_I, norm_mul, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_of_nonneg Real.pi_pos.le]
  refine ⟨k * (KA / c) + k * (KB / c) + π * k * ((R + 1) * KB / c) + 1, by positivity,
    fun τ z hτ hz hre hD1 => ?_⟩
  have hu : c * Real.exp (2 * π * z.im) ≤ ‖jInv τ - jInv z‖ :=
    le_trans (by nlinarith [Real.exp_pos (2 * π * τ.im)]) hD1
  have hne : jInv τ ≠ jInv z := fun h => by
    rw [h, sub_self, norm_zero] at hu; linarith [mul_pos hc (Real.exp_pos (2 * π * z.im))]
  obtain ⟨tP, tX, tPB, tXB⟩ := ht τ hτ
  obtain ⟨wG, wY, w1⟩ := hw z hz
  have hDt := hDb τ hτ
  have hxt := norm_xn_le_one hτ
  have hxt0 := norm_nonneg (xn τ)
  have hxz0 := norm_nonneg (xn z)
  -- the `A` numerator
  have hNA : ‖mGam z * mP (psi2A τ) (psi4A τ) τ + mb1 z / ModularForm.discriminant z *
      mX 1 (psi2A τ) (psi4A τ) τ + 2 * 1728 * 1 * ModularForm.discriminant τ * mY z‖ *
        ‖xn z‖ ≤ KA := by
    refine (mul_le_mul_of_nonneg_right norm_add₃_le hxz0).trans ?_
    simp only [norm_mul, show ‖(2 * 1728 * 1 : ℂ)‖ = 3456 by norm_num]
    have a1 := mul_le_mul wG tP (norm_nonneg _) hMw
    have a2 := mul_le_mul w1 tX (norm_nonneg _) hMw
    have a3 := mul_le_mul hDt wY (by positivity) hD
    nlinarith
  have hNB : ‖mGam z * mP (psi2B τ) (psi4B τ) τ + mb1 z / ModularForm.discriminant z *
      mX 0 (psi2B τ) (psi4B τ) τ + 2 * 1728 * 0 * ModularForm.discriminant τ * mY z‖ *
        ‖xn z‖ ≤ KB * ‖xn τ‖ := by
    simp only [mul_zero, zero_mul, add_zero]
    refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) hxz0).trans ?_
    simp only [norm_mul]
    have a1 := mul_le_mul wG tPB (norm_nonneg _) hMw
    have a2 := mul_le_mul w1 tXB (norm_nonneg _) hMw
    nlinarith
  have hA : ‖AMinusKer τ z‖ ≤ k * (KA / c) * Real.exp (-π * z.im) := by
    change ‖minusForm 1 (psi2A τ) (psi4A τ) (mb0 z) (mb1 z) (mb2 z) τ z‖ ≤ _
    rw [minusForm_eq_cusp _ _ _ hne, norm_mul, hk]
    have h := norm_div_le_of_xn_bound hc hNA hu
    calc k * _ ≤ k * (_ * Real.exp (-π * z.im)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have hBraw : ‖BMinusKer τ z‖ ≤ k * (KB * ‖xn τ‖ / c) * Real.exp (-π * z.im) := by
    change ‖minusForm 0 (psi2B τ) (psi4B τ) (mb0 z) (mb1 z) (mb2 z) τ z‖ ≤ _
    rw [minusForm_eq_cusp _ _ _ hne, norm_mul, hk]
    have h := norm_div_le_of_xn_bound hc hNB hu
    calc k * _ ≤ k * (_ * Real.exp (-π * z.im)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have hB : ‖BMinusKer τ z‖ ≤ k * (KB / c) * Real.exp (-π * z.im) := by
    refine hBraw.trans ?_
    gcongr
    exact mul_le_of_le_one_right (by positivity) hxt
  have hτB : ‖(τ : ℂ)‖ * ‖BMinusKer τ z‖ ≤ k * ((R + 1) * KB / c) * Real.exp (-π * z.im) := by
    have h1 := norm_tau_le_exp_pi hR hre
    have h2 : Real.exp (π * τ.im) * ‖xn τ‖ = 1 := by
      rw [norm_xn, ← Real.exp_add]; simp
    calc ‖(τ : ℂ)‖ * ‖BMinusKer τ z‖
        ≤ ((R + 1) * Real.exp (π * τ.im)) * (k * (KB * ‖xn τ‖ / c) * Real.exp (-π * z.im)) := by
          gcongr
      _ = k * ((R + 1) * KB * (Real.exp (π * τ.im) * ‖xn τ‖) / c) * Real.exp (-π * z.im) := by
          ring
      _ = _ := by rw [h2, mul_one]
  have hPhi : ‖PhiMinus τ z‖ ≤
      (k * (KA / c) + π * k * ((R + 1) * KB / c)) * Real.exp (-π * z.im) := by
    unfold PhiMinus
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, mul_one]
    have := mul_le_mul_of_nonneg_left hτB Real.pi_pos.le
    nlinarith
  have e0 : 0 < Real.exp (-π * z.im) := Real.exp_pos _
  have p1 : 0 ≤ k * (KA / c) := by positivity
  have p2 : 0 ≤ k * (KB / c) := by positivity
  have p3 : 0 ≤ π * k * ((R + 1) * KB / c) := by positivity
  refine ⟨hA.trans ?_, hB.trans ?_, hPhi.trans ?_⟩ <;>
    exact mul_le_mul_of_nonneg_right (by linarith) e0.le

/-- Minus-sector kernel bounds from the dimension-8 combined denominator bounds (only the
`j`-denominator component is used). -/
theorem kernel_minus_bounds_of_denom_bounds {R c : ℝ} (hR : 0 ≤ R) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ z : ℍ, 1 / 2 ≤ τ.im → 1 / 2 ≤ z.im → |τ.re| ≤ R →
      CKMRVDimEightKernels.DenomLowerBound c τ z →
      ‖AMinusKer τ z‖ ≤ C * Real.exp (-π * z.im) ∧
      ‖BMinusKer τ z‖ ≤ C * Real.exp (-π * z.im) ∧
      ‖PhiMinus τ z‖ ≤ C * Real.exp (-π * z.im) := by
  obtain ⟨C, hC, h⟩ := kernel_minus_bounds_of_jInv_bound hR hc
  exact ⟨C, hC, fun τ z hτ hz hre hD => h τ z hτ hz hre hD.1⟩

/-- All six dimension-24 kernel bounds, in the shape of the dimension-8
`CKMRVDimEightKernels.kernel_bounds_of_denom_bounds`. -/
theorem kernel_bounds_of_denom_bounds {R c : ℝ} (hR : 0 ≤ R) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ z : ℍ, 1 / 2 ≤ τ.im → 1 / 2 ≤ z.im → |τ.re| ≤ R →
      CKMRVDimEightKernels.DenomLowerBound c τ z →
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

/-! ### Section 3C: holomorphy off the orbit and exported contour bounds

Every `d = 24` kernel has the single level-`1` denominator `j(τ) - j(z)`, so it is a `GoodKer`
(jointly continuous off the `j`-diagonal and holomorphic in each variable there) by closure of
`GoodKer` under ring operations and division by `j(τ) - j(z)`. With the six-kernel
`kernel_bounds_of_denom_bounds` and the dimension-8 denominator lemmas (imported), the contour
bounds of dimension 8 carry over with the same names and statement shapes. -/

open MathlibExt.Analysis.Fourier.CKMRVDimEightKernels
  (DenomLowerBound boxSet isCompact_boxSet exists_denom_bounds_compact_tau
    exists_denom_bounds_compact_z exists_denom_bounds_high_z exists_denom_bounds_on_strips
    orbit_disjoint_of_im_between_hi orbit_disjoint_of_im_gt_ten_sevenths
    orbit_disjoint_strip_lo_im_band orbit_in_center_rect_hi)

/-- A function holomorphic on `ℍ` is continuous. -/
lemma HolH.continuous {f : ℍ → ℂ} (hf : HolH f) : Continuous f := by
  have h : f = (f ∘ ofComplex) ∘ UpperHalfPlane.coe := by ext z; simp
  rw [h]
  exact hf.continuousOn.comp_continuous UpperHalfPlane.continuous_coe fun z => z.im_pos

/-- Complex differentiability of `f ∘ ofComplex` at the point `z`. -/
def HolAt (f : ℍ → ℂ) (z : ℍ) : Prop := DifferentiableAt ℂ (fun w => f (ofComplex w)) (z : ℂ)

namespace HolAt

variable {f g : ℍ → ℂ} {z : ℍ}

lemma of_holH (hf : HolH f) (z : ℍ) : HolAt f z :=
  hf.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)

lemma add (hf : HolAt f z) (hg : HolAt g z) : HolAt (fun u => f u + g u) z :=
  DifferentiableAt.add hf hg

lemma sub (hf : HolAt f z) (hg : HolAt g z) : HolAt (fun u => f u - g u) z :=
  DifferentiableAt.sub hf hg

lemma mul (hf : HolAt f z) (hg : HolAt g z) : HolAt (fun u => f u * g u) z :=
  DifferentiableAt.mul hf hg

lemma div (hf : HolAt f z) (hg : HolAt g z) (h0 : g z ≠ 0) : HolAt (fun u => f u / g u) z :=
  DifferentiableAt.div hf hg (by simpa using h0)

end HolAt

/-- The pairs `(τ, z)` off the `j`-diagonal. -/
def jneSet : Set (ℍ × ℍ) := {p | jInv p.1 ≠ jInv p.2}

lemma holH_jInv : HolH jInv := differentiableOn_jInv

/-- A two-variable kernel that is jointly continuous off the `j`-diagonal and holomorphic in each
variable there. -/
def GoodKer (F : ℍ → ℍ → ℂ) : Prop :=
  ContinuousOn (fun p : ℍ × ℍ => F p.1 p.2) jneSet ∧
    ∀ τ z : ℍ, jInv τ ≠ jInv z → HolAt (F τ) z ∧ HolAt (fun t => F t z) τ

namespace GoodKer

variable {F G : ℍ → ℍ → ℂ}

lemma congr (hF : GoodKer F) (h : ∀ τ z, F τ z = G τ z) : GoodKer G := by
  have : F = G := funext fun τ => funext fun z => h τ z
  exact this ▸ hF

lemma left {f : ℍ → ℂ} (hf : HolH f) : GoodKer fun τ _ => f τ :=
  ⟨(hf.continuous.comp continuous_fst).continuousOn, fun τ _ _ =>
    ⟨differentiableAt_const _, HolAt.of_holH hf τ⟩⟩

lemma right {f : ℍ → ℂ} (hf : HolH f) : GoodKer fun _ z => f z :=
  ⟨(hf.continuous.comp continuous_snd).continuousOn, fun _ z _ =>
    ⟨HolAt.of_holH hf z, differentiableAt_const _⟩⟩

lemma const (c : ℂ) : GoodKer fun _ _ => c := right (HolH.const c)

lemma add (hF : GoodKer F) (hG : GoodKer G) : GoodKer fun τ z => F τ z + G τ z :=
  ⟨hF.1.add hG.1, fun τ z h => ⟨(hF.2 τ z h).1.add (hG.2 τ z h).1,
    (hF.2 τ z h).2.add (hG.2 τ z h).2⟩⟩

lemma sub (hF : GoodKer F) (hG : GoodKer G) : GoodKer fun τ z => F τ z - G τ z :=
  ⟨hF.1.sub hG.1, fun τ z h => ⟨(hF.2 τ z h).1.sub (hG.2 τ z h).1,
    (hF.2 τ z h).2.sub (hG.2 τ z h).2⟩⟩

lemma mul (hF : GoodKer F) (hG : GoodKer G) : GoodKer fun τ z => F τ z * G τ z :=
  ⟨hF.1.mul hG.1, fun τ z h => ⟨(hF.2 τ z h).1.mul (hG.2 τ z h).1,
    (hF.2 τ z h).2.mul (hG.2 τ z h).2⟩⟩

/-- Division by the level-`1` denominator `j(τ) - j(z)`. -/
lemma divJ (hF : GoodKer F) : GoodKer fun τ z => F τ z / (jInv τ - jInv z) := by
  have hJ : GoodKer fun τ z => jInv τ - jInv z := (left holH_jInv).sub (right holH_jInv)
  refine ⟨hF.1.div hJ.1 fun p hp => sub_ne_zero.mpr hp, fun τ z h => ⟨?_, ?_⟩⟩
  · exact (hF.2 τ z h).1.div (hJ.2 τ z h).1 (sub_ne_zero.mpr h)
  · exact (hF.2 τ z h).2.div (hJ.2 τ z h).2 (sub_ne_zero.mpr h)

end GoodKer

open GoodKer in
lemma goodKer_numGa : GoodKer numGa :=
  ((right holH_E2).mul ((left holH_disc).mul (right holH_N12))).sub
    ((left holH_E2).mul (((left holH_E₄).mul (left holH_E₆)).mul (right holH_E₄_div_disc)))

open GoodKer in
lemma goodKer_regGa : GoodKer regGa :=
  (((left holH_disc).mul (right holH_E₄_div_disc)).add
    (((left (holH_E₄.pow 3)).sub (left (holH_disc.const_mul 1008))).mul (right holH_omega))).sub
    ((left holH_E2).mul (((left holH_E₄).mul (left holH_E₆)).mul (right holH_omega)))

open GoodKer in
lemma goodKer_numGb : GoodKer numGb := by
  refine ((((right (holH_E2.pow 2)).mul (((left (holH_E₄.pow 2)).mul (left holH_E₆)).mul
    (right holH_inv_disc))).sub ((const 2).mul ((left holH_E2).mul ((right holH_E2).mul
      ((left holH_disc).mul (right holH_N12)))))).add
    ((left (holH_E2.pow 2)).mul (((left holH_E₄).mul (left holH_E₆)).mul
      (right holH_E₄_div_disc)))).congr fun τ z => ?_
  unfold numGb; ring

open GoodKer in
lemma goodKer_regGb : GoodKer regGb := by
  have hc : GoodKer fun τ z => (E₄ τ ^ 3 - 1008 * ModularForm.discriminant τ) * omega z :=
    ((left (holH_E₄.pow 3)).sub (left (holH_disc.const_mul 1008))).mul (right holH_omega)
  have hA : GoodKer fun τ z => ModularForm.discriminant τ *
      (E₄ z / ModularForm.discriminant z) := (left holH_disc).mul (right holH_E₄_div_disc)
  have hE : GoodKer fun τ z => E₄ τ * E₆ τ * omega z :=
    ((left holH_E₄).mul (left holH_E₆)).mul (right holH_omega)
  refine (((((left (holH_E₄.pow 2)).mul (left holH_E₆)).mul (right holH_omega)).sub
    ((const 2).mul ((left holH_E2).mul (hA.add hc)))).add
    ((left (holH_E2.pow 2)).mul hE)).congr fun τ z => ?_
  unfold regGb; ring

lemma goodKer_APlusKer : GoodKer APlusKer :=
  ((GoodKer.const _).mul (goodKer_numGa.divJ.add goodKer_regGa)).congr fun τ z => by
    rw [APlusKer, Ga_eq_split]

lemma goodKer_BPlusKer : GoodKer BPlusKer :=
  ((GoodKer.const _).mul (goodKer_numGb.divJ.add goodKer_regGb)).congr fun τ z => by
    rw [BPlusKer, Gb_eq_split]

lemma goodKer_PhiPlus : GoodKer PhiPlus :=
  (goodKer_APlusKer.add (((GoodKer.const _).mul (GoodKer.left HolH.coe)).mul
    goodKer_BPlusKer)).congr fun τ z => by rw [PhiPlus]

lemma holH_psi2 : HolH psi2 :=
  (((holH_theta3.pow 4).add (holH_theta4.pow 4)).mul holH_L).sub
    (((holH_theta3.pow 4).add (holH_theta2.pow 4)).mul holH_L_S)

lemma holH_psi2B : HolH psi2B := (holH_theta3.pow 4).add (holH_theta4.pow 4)

lemma holH_psi4B : HolH psi4B :=
  (((holH_theta3.pow 4).pow 2).add ((holH_theta4.pow 4).pow 2)).sub
    (((holH_theta2.pow 4).pow 2).const_mul 2)

lemma holH_psi4 : HolH psi4 :=
  ((((holH_theta3.pow 4).pow 2).add ((holH_theta4.pow 4).pow 2)).sub
    (((holH_theta2.pow 4).pow 2).const_mul 2)).mul holH_L |>.add
    (((((holH_theta3.pow 4).pow 2).add ((holH_theta2.pow 4).pow 2)).sub
      (((holH_theta4.pow 4).pow 2).const_mul 2)).mul holH_L_S)

lemma holH_psi2A : HolH psi2A := holH_psi2.sub ((HolH.coe.const_mul _).mul holH_psi2B)

lemma holH_psi4A : HolH psi4A := holH_psi4.sub ((HolH.coe.const_mul _).mul holH_psi4B)

open GoodKer in
/-- The minus-sector form with holomorphic `τ`-row and `w`-column is a good kernel. -/
lemma goodKer_minusForm (c : ℂ) {r2 r4 b0 b1 b2 : ℍ → ℂ} (h2 : HolH r2) (h4 : HolH r4)
    (g0 : HolH b0) (g1 : HolH b1) (g2 : HolH b2) :
    GoodKer fun τ w => minusForm c (r2 τ) (r4 τ) (b0 w) (b1 w) (b2 w) τ w := by
  have hJ : GoodKer fun τ w => jInv τ - jInv w := (left holH_jInv).sub (right holH_jInv)
  have hbr : GoodKer fun τ w =>
      c * ModularForm.discriminant τ * (-2 * 1728 * b0 w - 2 * 1728 * (jInv τ - jInv w) * b1 w) +
        E₄ τ * E₆ τ * r2 τ * ((jInv τ + 2 * (jInv τ - jInv w)) * b1 w - b2 w) +
        E₄ τ ^ 2 * r4 τ * ((1728 - 2 * (jInv τ - jInv w) - jInv τ) * b1 w + b2 w) :=
    ((((const c).mul (left holH_disc)).mul (((const (-2 * 1728)).mul (right g0)).sub
      (((const (2 * 1728)).mul hJ).mul (right g1)))).add
      ((((left holH_E₄).mul (left holH_E₆)).mul (left h2)).mul
        ((((left holH_jInv).add ((const 2).mul hJ)).mul (right g1)).sub (right g2)))).add
      (((left (holH_E₄.pow 2)).mul (left h4)).mul
        ((((const 1728).sub ((const 2).mul hJ)).sub (left holH_jInv)).mul (right g1) |>.add
          (right g2)))
  refine (((const (-I / (1728 * π))).mul (right holH_inv_disc)).mul hbr.divJ).congr
    fun τ w => ?_
  unfold minusForm
  simp only [div_eq_mul_inv, mul_inv]
  ring

lemma goodKer_AMinusKer : GoodKer AMinusKer :=
  goodKer_minusForm 1 holH_psi2A holH_psi4A holH_mb0 holH_mb1 holH_mb2

lemma goodKer_BMinusKer : GoodKer BMinusKer :=
  goodKer_minusForm 0 holH_psi2B holH_psi4B holH_mb0 holH_mb1 holH_mb2

lemma goodKer_PhiMinus : GoodKer PhiMinus :=
  (goodKer_AMinusKer.add (((GoodKer.const _).mul (GoodKer.left HolH.coe)).mul
    goodKer_BMinusKer)).congr fun τ z => by rw [PhiMinus]

/-! #### Holomorphy off the orbit -/

/-- Off the `SL(2, ℤ)`-orbit of `τ`, `j(z) ≠ j(τ)`: the only denominator of the `d = 24`
kernels. -/
lemma jInv_ne_of_orbit_disjoint {τ z : ℍ} (hdisj : ∀ γ : SL(2, ℤ), z ≠ γ • τ) :
    jInv τ ≠ jInv z := fun h0 => by
  obtain ⟨γ, hγ⟩ := (jInv_eq_iff z τ).mp h0.symm
  exact hdisj γ hγ

/-- Joint continuity of all six generating kernels off the `j`-diagonal. -/
theorem continuousOn_kernels :
    ContinuousOn (fun p : ℍ × ℍ => APlusKer p.1 p.2) jneSet ∧
    ContinuousOn (fun p : ℍ × ℍ => BPlusKer p.1 p.2) jneSet ∧
    ContinuousOn (fun p : ℍ × ℍ => PhiPlus p.1 p.2) jneSet ∧
    ContinuousOn (fun p : ℍ × ℍ => AMinusKer p.1 p.2) jneSet ∧
    ContinuousOn (fun p : ℍ × ℍ => BMinusKer p.1 p.2) jneSet ∧
    ContinuousOn (fun p : ℍ × ℍ => PhiMinus p.1 p.2) jneSet :=
  ⟨goodKer_APlusKer.1, goodKer_BPlusKer.1, goodKer_PhiPlus.1, goodKer_AMinusKer.1,
    goodKer_BMinusKer.1, goodKer_PhiMinus.1⟩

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
  have h := jInv_ne_of_orbit_disjoint hdisj
  exact ⟨(goodKer_APlusKer.2 τ z h).1, (goodKer_BPlusKer.2 τ z h).1, (goodKer_PhiPlus.2 τ z h).1,
    (goodKer_AMinusKer.2 τ z h).1, (goodKer_BMinusKer.2 τ z h).1, (goodKer_PhiMinus.2 τ z h).1⟩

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
  have h := jInv_ne_of_orbit_disjoint hdisj
  exact ⟨(goodKer_APlusKer.2 τ z h).2, (goodKer_BPlusKer.2 τ z h).2, (goodKer_PhiPlus.2 τ z h).2,
    (goodKer_AMinusKer.2 τ z h).2, (goodKer_BMinusKer.2 τ z h).2, (goodKer_PhiMinus.2 τ z h).2⟩

/-- Removable singularity of `APlusKer(τ, ·)` at `z = τ` when `E₄(τ) ≠ 0, E₆(τ) ≠ 0`. -/
theorem exists_tendsto_APlusKer_at_self {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => APlusKer τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  obtain ⟨L, hL⟩ := exists_tendsto_Ga_at_self h4 h6
  exact ⟨_, tendsto_const_nhds.mul hL⟩

/-- Removable singularity of `BPlusKer(τ, ·)` at `z = τ` when `E₄(τ) ≠ 0, E₆(τ) ≠ 0`. -/
theorem exists_tendsto_BPlusKer_at_self {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => BPlusKer τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  obtain ⟨L, hL⟩ := exists_tendsto_Gb_at_self h4 h6
  exact ⟨_, tendsto_const_nhds.mul hL⟩

/-- Removable singularity of `AMinusKer(τ, ·)` at `z = τ` when `E₄(τ) ≠ 0, E₆(τ) ≠ 0`. -/
theorem exists_tendsto_AMinusKer_at_self {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => AMinusKer τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  obtain ⟨Lp, hLp⟩ := exists_tendsto_PhiMinus_at_self h4 h6
  obtain ⟨Lb, hLb⟩ := exists_tendsto_BMinusKer_at_self h4 h6
  refine ⟨Lp - π * I * (τ : ℂ) * Lb, (hLp.sub (tendsto_const_nhds.mul hLb)).congr fun w => ?_⟩
  unfold PhiMinus; ring

/-! #### Exported contour bounds -/

private lemma continuous_S_smul : Continuous (fun z : ℍ => ModularGroup.S • z) :=
  continuous_const_smul (ModularGroup.S : GL (Fin 2) ℝ)

private lemma exists_bound_six_kernels_compact {K₁ K₂ : Set ℍ} (hK₁ : IsCompact K₁)
    (hK₂ : IsCompact K₂) (hdisj : ∀ τ ∈ K₁, ∀ z ∈ K₂, ∀ γ : SL(2, ℤ), z ≠ γ • τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ ∈ K₁, ∀ z ∈ K₂,
      ‖APlusKer τ z‖ ≤ C ∧ ‖BPlusKer τ z‖ ≤ C ∧ ‖PhiPlus τ z‖ ≤ C ∧
      ‖AMinusKer τ z‖ ≤ C ∧ ‖BMinusKer τ z‖ ≤ C ∧ ‖PhiMinus τ z‖ ≤ C := by
  have hK : IsCompact (K₁ ×ˢ K₂) := hK₁.prod hK₂
  have hsub : K₁ ×ˢ K₂ ⊆ jneSet := fun p hp =>
    jInv_ne_of_orbit_disjoint (hdisj p.1 hp.1 p.2 hp.2)
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := continuousOn_kernels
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

/-- `‖w¹⁰ x‖ ≤ K⁵ C` from `‖w‖² ≤ K` and `‖x‖ ≤ C`. -/
private lemma norm_pow_ten_mul_le {w x : ℂ} {K C : ℝ} (hw : ‖w‖ ^ 2 ≤ K) (hx : ‖x‖ ≤ C) :
    ‖w ^ 10 * x‖ ≤ K ^ 5 * C := by
  rw [norm_mul, norm_pow]
  have h10 : ‖w‖ ^ 10 ≤ K ^ 5 := by
    calc ‖w‖ ^ 10 = (‖w‖ ^ 2) ^ 5 := by ring
      _ ≤ K ^ 5 := pow_le_pow_left₀ (sq_nonneg _) hw 5
  exact mul_le_mul h10 hx (norm_nonneg _) ((pow_nonneg (norm_nonneg w) 10).trans h10)

/-- The four `S`-transformed kernels on the line through `w`, from bounds on the six kernels at
`S • w`. -/
private lemma g3_bounds_of_kernel_bounds {τ w : ℍ} {K C : ℝ} (hw : ‖(w : ℂ)‖ ^ 2 ≤ K)
    (hP : ‖PhiPlus τ (ModularGroup.S • w)‖ ≤ C) (hM : ‖PhiMinus τ (ModularGroup.S • w)‖ ≤ C)
    (hBP : ‖BPlusKer τ (ModularGroup.S • w)‖ ≤ C) (hBM : ‖BMinusKer τ (ModularGroup.S • w)‖ ≤ C) :
    ‖g3Plus τ w‖ ≤ K ^ 5 * C ∧ ‖g3Minus τ w‖ ≤ K ^ 5 * C ∧
      ‖g3BPlus τ w‖ ≤ K ^ 5 * C ∧ ‖g3BMinus τ w‖ ≤ K ^ 5 * C := by
  unfold g3Plus g3Minus g3BPlus g3BMinus
  rw [norm_neg, norm_neg]
  exact ⟨norm_pow_ten_mul_le hw hP, norm_pow_ten_mul_le hw hM, norm_pow_ten_mul_le hw hBP,
    norm_pow_ten_mul_le hw hBM⟩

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
  have hKz_cpt : IsCompact K_z :=
    (isCompact_boxSet zero_lt_one).image continuous_S_smul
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
  obtain ⟨c, hc, hD⟩ := exists_denom_bounds_compact_z (a₁ := -1 / 2)
    (b₁ := 1 / 2) (y₁ := 11 / 10) (by norm_num) hKz_cpt hKz_im fun τ _ _ hτ _ hwz γ => by
      rcases hwz with ⟨w, ⟨_, _, h3, h4⟩, rfl⟩
      intro heq
      have hw : w = (ModularGroup.S⁻¹ * γ) • τ := by
        rw [mul_smul, ← heq, inv_smul_smul]
      exact orbit_disjoint_of_im_between_hi hτ (by linarith) (by linarith)
        _ hw
  obtain ⟨C₀, hC₀, hK⟩ := kernel_bounds_of_denom_bounds (R := 1 / 2) (by norm_num) hc
  refine ⟨2 ^ 5 * C₀, by positivity, fun τ hre hτ s hs1 hs2 => ?_⟩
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
  have hC₁ : C₀ ≤ 2 ^ 5 * C₀ := by nlinarith
  obtain ⟨g1, g2, g3, g4⟩ := g3_bounds_of_kernel_bounds hw2 h3' h6' h2' h5'
  exact ⟨h1'.trans hC₁, h2'.trans hC₁, h3'.trans hC₁, h4'.trans hC₁, h5'.trans hC₁,
    h6'.trans hC₁, g1, g2, g3, g4⟩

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
    (isCompact_boxSet (by norm_num) : IsCompact K_w).image
      continuous_S_smul
  obtain ⟨C₀, hC₀, hbd⟩ := exists_bound_six_kernels_compact hK₁ hK₂
    fun τ hτ _ hSw γ => by
      rcases hSw with ⟨w, ⟨_, _, h3, _⟩, rfl⟩
      intro heq
      have hw : w = (ModularGroup.S⁻¹ * γ) • τ := by rw [mul_smul, ← heq, inv_smul_smul]
      exact orbit_disjoint_of_im_gt_ten_sevenths hτ.2.2.1 hτ.2.2.2
        (by linarith) _ hw
  refine ⟨4 ^ 5 * C₀, by positivity, fun τ hre hτ1 hτ2 s hs1 hs2 => ?_⟩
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
  have hC₁ : C₀ ≤ 4 ^ 5 * C₀ := by nlinarith
  obtain ⟨g1, g2, g3, g4⟩ := g3_bounds_of_kernel_bounds hw2 h3 h6 h2 h5
  exact ⟨h1.trans hC₁, h2.trans hC₁, h3.trans hC₁, h4.trans hC₁, h5.trans hC₁,
    h6.trans hC₁, g1, g2, g3, g4⟩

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

/-! ### Section 4: inputs for the dimension-24 construction

#### Cusp decay in `τ` to order `q²` (plus sector) -/

lemma CuspJet.bound_q_div_disc {f : ℍ → ℂ} (h : CuspJet f 0 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
      ‖f z / ModularForm.discriminant z‖ ≤ M * ‖qn z‖ := by
  obtain ⟨M, hM, h⟩ := h.bound_q2
  refine ⟨M * 2 ^ 40, by positivity, fun z hz => ?_⟩
  have hq : 0 < ‖qn z‖ := by rw [norm_qn]; exact Real.exp_pos _
  have hd := norm_disc_ge z hz
  rw [norm_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) hd)]
  calc ‖f z‖ ≤ M * ‖qn z‖ ^ 2 := h z hz
    _ = M * 2 ^ 40 * ‖qn z‖ * ((1 / (2 : ℝ) ^ 40) * ‖qn z‖) := by field_simp
    _ ≤ M * 2 ^ 40 * ‖qn z‖ * ‖ModularForm.discriminant z‖ := by gcongr

/-- A function of `τ` that is `O(q)` on `{Im τ ≥ 1/2}`. -/
def QSmall (f : ℍ → ℂ) : Prop := ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℍ, 1 / 2 ≤ τ.im → ‖f τ‖ ≤ M * ‖qn τ‖

lemma QSmall.of_jet {f : ℍ → ℂ} {b : ℂ} (h : CuspJet f 0 b) : QSmall f := h.bound_q

lemma QSmall.lin4 {f₁ f₂ f₃ f₄ f₅ : ℍ → ℂ} (h₁ : QSmall f₁) (h₂ : QSmall f₂) (h₃ : QSmall f₃)
    (h₄ : QSmall f₄) (h₅ : QSmall f₅) (c₁ c₂ c₃ c₄ c₅ : ℂ) :
    QSmall fun τ => f₁ τ * c₁ + f₂ τ * c₂ + f₃ τ * c₃ + f₄ τ * c₄ + f₅ τ * c₅ := by
  obtain ⟨M₁, hM₁, h₁⟩ := h₁
  obtain ⟨M₂, hM₂, h₂⟩ := h₂
  obtain ⟨M₃, hM₃, h₃⟩ := h₃
  obtain ⟨M₄, hM₄, h₄⟩ := h₄
  obtain ⟨M₅, hM₅, h₅⟩ := h₅
  refine ⟨M₁ * ‖c₁‖ + M₂ * ‖c₂‖ + M₃ * ‖c₃‖ + M₄ * ‖c₄‖ + M₅ * ‖c₅‖, by positivity,
    fun τ hτ => ?_⟩
  have e₁ : ‖f₁ τ * c₁‖ ≤ M₁ * ‖qn τ‖ * ‖c₁‖ := by rw [norm_mul]; gcongr; exact h₁ τ hτ
  have e₂ : ‖f₂ τ * c₂‖ ≤ M₂ * ‖qn τ‖ * ‖c₂‖ := by rw [norm_mul]; gcongr; exact h₂ τ hτ
  have e₃ : ‖f₃ τ * c₃‖ ≤ M₃ * ‖qn τ‖ * ‖c₃‖ := by rw [norm_mul]; gcongr; exact h₃ τ hτ
  have e₄ : ‖f₄ τ * c₄‖ ≤ M₄ * ‖qn τ‖ * ‖c₄‖ := by rw [norm_mul]; gcongr; exact h₄ τ hτ
  have e₅ : ‖f₅ τ * c₅‖ ≤ M₅ * ‖qn τ‖ * ‖c₅‖ := by rw [norm_mul]; gcongr; exact h₅ τ hτ
  calc _ ≤ ‖f₁ τ * c₁‖ + ‖f₂ τ * c₂‖ + ‖f₃ τ * c₃‖ + ‖f₄ τ * c₄‖ + ‖f₅ τ * c₅‖ := by
        refine (norm_add_le _ _).trans ?_; gcongr
        refine (norm_add_le _ _).trans ?_; gcongr
        refine (norm_add_le _ _).trans ?_; gcongr
        exact norm_add_le _ _
    _ ≤ _ := by nlinarith

lemma qSmall_tFA_sub : QSmall fun τ => tFA τ - 1008 := by
  have hj : CuspJet (fun z => E₄ z ^ 4 * (E₄ z ^ 2 - E2 z * E₆ z) -
      1008 * ModularForm.discriminant z) 0 0 :=
    (((cuspJet_E₄.pow 4).mul ((cuspJet_E₄.pow 2).sub (cuspJet_E2.mul cuspJet_E₆))).sub
      (cuspJet_disc.const_mul 1008)).congr_ab (by norm_num) (by norm_num)
  obtain ⟨M, hM, h⟩ := hj.bound_q_div_disc
  refine ⟨M, hM, fun τ hτ => ?_⟩
  have hd := disc_ne_zero τ
  have : tFA τ - 1008 = (E₄ τ ^ 4 * (E₄ τ ^ 2 - E2 τ * E₆ τ) -
      1008 * ModularForm.discriminant τ) / ModularForm.discriminant τ := by
    unfold tFA; field_simp
  change ‖tFA τ - 1008‖ ≤ _
  rw [this]; exact h τ hτ

lemma qSmall_tFB_add : QSmall fun τ => tFB τ + 1728 := by
  have hj : CuspJet (fun z => E₄ z ^ 4 * (E2 z ^ 2 * E₆ z - 2 * E2 z * E₄ z ^ 2 +
      E₄ z * E₆ z) + 1728 * ModularForm.discriminant z) 0 0 :=
    (((cuspJet_E₄.pow 4).mul ((((cuspJet_E2.pow 2).mul cuspJet_E₆).sub
      ((cuspJet_E2.const_mul 2).mul (cuspJet_E₄.pow 2))).add
        (cuspJet_E₄.mul cuspJet_E₆))).add (cuspJet_disc.const_mul 1728)).congr_ab
      (by norm_num) (by norm_num)
  obtain ⟨M, hM, h⟩ := hj.bound_q_div_disc
  refine ⟨M, hM, fun τ hτ => ?_⟩
  have hd := disc_ne_zero τ
  have : tFB τ + 1728 = (E₄ τ ^ 4 * (E2 τ ^ 2 * E₆ τ - 2 * E2 τ * E₄ τ ^ 2 +
      E₄ τ * E₆ τ) + 1728 * ModularForm.discriminant τ) / ModularForm.discriminant τ := by
    unfold tFB; field_simp
  change ‖tFB τ + 1728‖ ≤ _
  rw [this]; exact h τ hτ

lemma omega_zG_relA (z : ℍ) :
    1008 * MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.omega z + zG2 z + zG3 z = 0 := by
  have hz := disc_ne_zero z
  unfold MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.omega zG2 zG3
  field_simp; ring

lemma omega_zG_relB (z : ℍ) :
    -1728 * MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.omega z - zG2 z - 2 * zG3 z +
      zG5 z = 0 := by
  have hz := disc_ne_zero z
  unfold MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.omega zG2 zG3 zG5
  field_simp; ring

/-- For fixed `z`, the numerator of `Ga` is `O(q_τ)`: its `q_τ⁰`-coefficient vanishes. -/
lemma qSmall_cuspNumGa (z : ℍ) : QSmall fun τ => cuspNumGa τ z := by
  have h := QSmall.lin4 qSmall_tFA_sub
    (QSmall.of_jet ((((cuspJet_E2.mul cuspJet_E₄).mul cuspJet_E₆).sub
      (CuspJet.const 1)).congr_ab (by norm_num) (by norm_num) : CuspJet _ 0 (-288)))
    (QSmall.of_jet (((cuspJet_E₄.pow 3).sub (CuspJet.const 1)).congr_ab
      (by norm_num) (by norm_num) : CuspJet _ 0 720))
    (QSmall.of_jet cuspJet_disc) (QSmall.of_jet (CuspJet.const 0))
    (MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.omega z) (zG2 z) (zG3 z) (zG4 z) 0
  obtain ⟨M, hM, h⟩ := h
  refine ⟨M, hM, fun τ hτ => ?_⟩
  convert h τ hτ using 2
  unfold cuspNumGa
  linear_combination omega_zG_relA z

/-- For fixed `z`, the numerator of `Gb` is `O(q_τ)`. -/
lemma qSmall_cuspNumGb (z : ℍ) : QSmall fun τ => cuspNumGb τ z := by
  have h := QSmall.lin4 qSmall_tFB_add
    (QSmall.of_jet (((((cuspJet_E2.pow 2).mul cuspJet_E₄).mul cuspJet_E₆).sub
      (CuspJet.const 1)).congr_ab (by norm_num) (by norm_num) : CuspJet _ 0 (-312)))
    (QSmall.of_jet ((((cuspJet_E2.const_mul 2).mul (cuspJet_E₄.pow 3)).sub
      (CuspJet.const 2)).congr_ab (by norm_num) (by norm_num) : CuspJet _ 0 1392))
    (QSmall.of_jet (((cuspJet_E2.const_mul 2).mul cuspJet_disc).congr_ab
      (by norm_num) (by norm_num) : CuspJet _ 0 2))
    (QSmall.of_jet ((((cuspJet_E₄.pow 2).mul cuspJet_E₆).sub (CuspJet.const 1)).congr_ab
      (by norm_num) (by norm_num) : CuspJet _ 0 (-24)))
    (MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.omega z) (-zG2 z) (-zG3 z)
    (-zG4 z) (zG5 z)
  obtain ⟨M, hM, h⟩ := h
  refine ⟨M, hM, fun τ hτ => ?_⟩
  convert h τ hτ using 2
  unfold cuspNumGb
  linear_combination omega_zG_relB z

/-- `‖j(τ) - j(z)‖ ≥ e^{2π Im τ} / 4` for `Im τ` large, `z` fixed. -/
lemma exists_jInv_sub_lower' (z : ℍ) :
    ∃ Y : ℝ, 1 / 2 ≤ Y ∧ ∀ τ : ℍ, Y ≤ τ.im →
      (1 / 4 : ℝ) * Real.exp (2 * π * τ.im) ≤ ‖jInv τ - jInv z‖ := by
  have hev : ∀ {a : ℝ}, 0 < a → ∀ c : ℝ, ∀ᶠ y : ℝ in atTop, c ≤ Real.exp (a * y) :=
    fun ha c => (Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop ha)).eventually (eventually_ge_atTop c)
  obtain ⟨Y, hY⟩ := eventually_atTop.mp
    ((hev Real.pi_pos ((2 : ℝ) ^ 76)).and
      ((hev (by positivity : (0 : ℝ) < 2 * π) (4 * ‖jInv z‖)).and
        (eventually_ge_atTop (1 / 2 : ℝ))))
  refine ⟨max Y (1 / 2), le_max_right _ _, fun τ hτ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hY τ.im (le_of_max_le_left hτ)
  have herr := CKMRVDimEightKernels.norm_jInv_sub_exp_le_of_half_le h3
  have htri := norm_sub_norm_le (cexp (-2 * π * I * (τ : ℂ))) (jInv τ)
  have hce : ‖cexp (-2 * π * I * (τ : ℂ))‖ = Real.exp (2 * π * τ.im) := by
    rw [Complex.norm_exp]; congr 1
    have : (-2 * π * I * (τ : ℂ)) = ((-2 * π : ℝ) : ℂ) * (I * (τ : ℂ)) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]; ring
  rw [norm_sub_rev, hce] at htri
  have htri2 := norm_sub_norm_le (jInv τ) (jInv z)
  have he : Real.exp (2 * π * τ.im) = Real.exp (π * τ.im) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hpos := Real.exp_pos (π * τ.im)
  nlinarith

private lemma tau_decay_of_qSmall {N : ℍ → ℂ} (hN : QSmall N) (z : ℍ) :
    ∃ Y C : ℝ, 1 / 2 ≤ Y ∧ 0 < C ∧ ∀ τ : ℍ, Y ≤ τ.im →
      ‖N τ / (jInv τ - jInv z)‖ ≤ C * Real.exp (-4 * π * τ.im) := by
  obtain ⟨M, hM, hN⟩ := hN
  obtain ⟨Y, hY, hj⟩ := exists_jInv_sub_lower' z
  refine ⟨Y, 4 * M + 1, hY, by positivity, fun τ hτ => ?_⟩
  have hτ2 : 1 / 2 ≤ τ.im := hY.trans hτ
  have hjτ := hj τ hτ
  have hpos : 0 < (1 / 4 : ℝ) * Real.exp (2 * π * τ.im) := by positivity
  have he : Real.exp (-2 * π * τ.im) * Real.exp (2 * π * τ.im) = 1 := by
    rw [← Real.exp_add]; simp
  have he4 : Real.exp (-4 * π * τ.im) = Real.exp (-2 * π * τ.im) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [norm_div, div_le_iff₀ (hpos.trans_le hjτ)]
  have h1 := hN τ hτ2
  rw [norm_qn] at h1
  have hq := Real.exp_pos (-2 * π * τ.im)
  calc ‖N τ‖ ≤ M * Real.exp (-2 * π * τ.im) := h1
    _ = 4 * M * Real.exp (-4 * π * τ.im) * ((1 / 4) * Real.exp (2 * π * τ.im)) := by
        rw [he4]; linear_combination (-M * Real.exp (-2 * π * τ.im)) * he
    _ ≤ (4 * M + 1) * Real.exp (-4 * π * τ.im) * ‖jInv τ - jInv z‖ := by
        gcongr; linarith

/-- **Plus sector at the cusp, to order `q²`:** for fixed `z`, `A₊(τ, z)` and `B₊(τ, z)` are
`O(e^{-4π Im τ})` as `Im τ → ∞`, uniformly in `Re τ` (their `q_τ`-expansions start at `q_τ²`). -/
theorem exists_plus_AB_tau_decay (z : ℍ) :
    ∃ Y C : ℝ, 1 / 2 ≤ Y ∧ 0 < C ∧ ∀ τ : ℍ, Y ≤ τ.im →
      ‖APlusKer τ z‖ ≤ C * Real.exp (-4 * π * τ.im) ∧
      ‖BPlusKer τ z‖ ≤ C * Real.exp (-4 * π * τ.im) := by
  obtain ⟨Ya, Ca, hYa, hCa, ha⟩ := tau_decay_of_qSmall (qSmall_cuspNumGa z) z
  obtain ⟨Yb, Cb, hYb, hCb, hb⟩ := tau_decay_of_qSmall (qSmall_cuspNumGb z) z
  obtain ⟨Yj, hYj, hj⟩ := exists_jInv_sub_lower' z
  refine ⟨max (max Ya Yb) Yj, π / 3 * Ca + π / 18 * Cb, le_max_of_le_right hYj,
    by positivity, fun τ hτ => ?_⟩
  have hτa : Ya ≤ τ.im := le_trans (le_max_left _ _) (le_of_max_le_left hτ)
  have hτb : Yb ≤ τ.im := le_trans (le_max_right _ _) (le_of_max_le_left hτ)
  have hτj : Yj ≤ τ.im := le_of_max_le_right hτ
  have hjne : jInv τ ≠ jInv z := fun h => by
    have := hj τ hτj
    rw [h, sub_self, norm_zero] at this
    linarith [Real.exp_pos (2 * π * τ.im)]
  have hGa := ha τ hτa
  have hGb := hb τ hτb
  rw [← Ga_eq_cusp_factor τ z hjne] at hGa
  rw [← Gb_eq_cusp_factor τ z hjne] at hGb
  have he := Real.exp_pos (-4 * π * τ.im)
  have hA : ‖APlusKer τ z‖ = π / 3 * ‖Ga τ z‖ := by
    unfold APlusKer
    rw [norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
  have hB : ‖BPlusKer τ z‖ = π / 18 * ‖Gb τ z‖ := by
    unfold BPlusKer
    rw [norm_mul, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
  have hpa : 0 ≤ π / 3 * Ca := by positivity
  have hpb : 0 ≤ π / 18 * Cb := by positivity
  constructor
  · rw [hA]
    calc π / 3 * ‖Ga τ z‖ ≤ π / 3 * (Ca * Real.exp (-4 * π * τ.im)) := by gcongr
      _ ≤ _ := by rw [← mul_assoc]; gcongr; linarith
  · rw [hB]
    calc π / 18 * ‖Gb τ z‖ ≤ π / 18 * (Cb * Real.exp (-4 * π * τ.im)) := by gcongr
      _ ≤ _ := by rw [← mul_assoc]; gcongr; linarith


/-! #### Growth of `g3` high up (`τ` fixed) -/

private lemma exp_two_pi_mul_inv (y : ℝ) :
    Real.exp (-2 * π * y) * Real.exp (2 * π * y) = 1 := by
  rw [← Real.exp_add]; simp

/-- For fixed `τ`, eventually in `w`: `e^{2π Im w} / 4 ≤ ‖j(τ) - j(w)‖`. -/
lemma exists_jInv_sub_lower_w (τ : ℍ) :
    ∃ Y : ℝ, 1 / 2 ≤ Y ∧ ∀ w : ℍ, Y ≤ w.im →
      (1 / 4 : ℝ) * Real.exp (2 * π * w.im) ≤ ‖jInv τ - jInv w‖ := by
  obtain ⟨Y, hY, h⟩ := exists_jInv_sub_lower' τ
  exact ⟨Y, hY, fun w hw => by rw [norm_sub_rev]; exact h w hw⟩

/-- Bound for the `w`-dependent building blocks of `g3PlusP1`, `g3PlusP2` high up. -/
private lemma norm_blocks_high {τ w : ℍ} (hw : 1 / 2 ≤ w.im)
    (hJ : (1 / 4 : ℝ) * Real.exp (2 * π * w.im) ≤ ‖jInv τ - jInv w‖) :
    ‖K12 τ w‖ ≤ ‖ModularForm.discriminant τ‖ * (400 ^ 2 * 800 * (2 ^ 40) ^ 2 * 4) *
        Real.exp (2 * π * w.im) ∧
      ‖K14 τ w‖ ≤ ‖E₄ τ ^ 2 * E₆ τ‖ * (2 ^ 40 * 4) ∧
      ‖(ModularForm.discriminant w)⁻¹‖ ≤ 2 ^ 40 * Real.exp (2 * π * w.im) := by
  obtain ⟨-, b4, b6⟩ := norm_E2_E₄_E₆_le_of_half_le hw
  have hD := (norm_discriminant_bounds_of_half_le hw).1
  set e := Real.exp (2 * π * w.im)
  set e' := Real.exp (-2 * π * w.im)
  have hee : e' * e = 1 := exp_two_pi_mul_inv w.im
  have he : 0 < e := Real.exp_pos _
  have he' : 0 < e' := Real.exp_pos _
  have hDpos : 0 < ‖ModularForm.discriminant w‖ := lt_of_lt_of_le (by positivity) hD
  have hJpos : 0 < ‖jInv τ - jInv w‖ := lt_of_lt_of_le (by positivity) hJ
  have hDinv : ‖(ModularForm.discriminant w)⁻¹‖ ≤ 2 ^ 40 * e := by
    rw [norm_inv, inv_le_iff_one_le_mul₀ hDpos]
    calc (1 : ℝ) = 2 ^ 40 * e * ((1 / 2 ^ 40) * e') := by field_simp; linarith
      _ ≤ 2 ^ 40 * e * ‖ModularForm.discriminant w‖ := by gcongr
  have hJinv : ‖jInv τ - jInv w‖⁻¹ ≤ 4 * e' := by
    rw [inv_le_iff_one_le_mul₀ hJpos]
    calc (1 : ℝ) = 4 * e' * ((1 / 4) * e) := by linear_combination -hee
      _ ≤ 4 * e' * ‖jInv τ - jInv w‖ := by gcongr
  refine ⟨?_, ?_, hDinv⟩
  · have : K12 τ w = ModularForm.discriminant τ * (E₄ w ^ 2 * E₆ w) *
        ((ModularForm.discriminant w)⁻¹) ^ 2 * (jInv τ - jInv w)⁻¹ := by
      unfold K12; field_simp
    rw [this, norm_mul, norm_mul, norm_mul, norm_pow, norm_inv (jInv τ - jInv w), norm_mul,
      norm_pow]
    calc ‖ModularForm.discriminant τ‖ * (‖E₄ w‖ ^ 2 * ‖E₆ w‖) *
          ‖(ModularForm.discriminant w)⁻¹‖ ^ 2 * ‖jInv τ - jInv w‖⁻¹
        ≤ ‖ModularForm.discriminant τ‖ * (400 ^ 2 * 800) * (2 ^ 40 * e) ^ 2 * (4 * e') := by
          gcongr
      _ = _ := by linear_combination (‖ModularForm.discriminant τ‖ * (400 ^ 2 * 800) *
            (2 ^ 40) ^ 2 * 4 * e) * hee
  · have : K14 τ w = (E₄ τ ^ 2 * E₆ τ) * (ModularForm.discriminant w)⁻¹ *
        (jInv τ - jInv w)⁻¹ := by
      unfold K14; field_simp
    rw [this, norm_mul, norm_mul, norm_inv (jInv τ - jInv w)]
    calc ‖E₄ τ ^ 2 * E₆ τ‖ * ‖(ModularForm.discriminant w)⁻¹‖ * ‖jInv τ - jInv w‖⁻¹
        ≤ ‖E₄ τ ^ 2 * E₆ τ‖ * (2 ^ 40 * e) * (4 * e') := by gcongr
      _ = _ := by linear_combination (‖E₄ τ ^ 2 * E₆ τ‖ * 2 ^ 40 * 4) * hee

/-- A combination `a K₁₂ + b E₂(w) K₁₄ + c K₁₄ + d E₂(w)/Δ(w) + e/Δ(w)` is `O(e^{2π Im w})`. -/
private lemma norm_comb_high {τ w : ℍ} (hw : 1 / 2 ≤ w.im)
    (hJ : (1 / 4 : ℝ) * Real.exp (2 * π * w.im) ≤ ‖jInv τ - jInv w‖) (a b c d e : ℂ) :
    ‖a * K12 τ w + b * (E2 w * K14 τ w) + c * K14 τ w +
        d * (E2 w * (ModularForm.discriminant w)⁻¹) + e * (ModularForm.discriminant w)⁻¹‖ ≤
      (‖a‖ * (‖ModularForm.discriminant τ‖ * (400 ^ 2 * 800 * (2 ^ 40) ^ 2 * 4)) +
        ‖b‖ * (40 * (‖E₄ τ ^ 2 * E₆ τ‖ * (2 ^ 40 * 4))) +
        ‖c‖ * (‖E₄ τ ^ 2 * E₆ τ‖ * (2 ^ 40 * 4)) + ‖d‖ * (40 * 2 ^ 40) + ‖e‖ * 2 ^ 40) *
        Real.exp (2 * π * w.im) := by
  obtain ⟨h12, h14, hD⟩ := norm_blocks_high hw hJ
  obtain ⟨b2, -, -⟩ := norm_E2_E₄_E₆_le_of_half_le hw
  have he1 : 1 ≤ Real.exp (2 * π * w.im) := Real.one_le_exp (by positivity)
  set E := Real.exp (2 * π * w.im)
  set k14 := ‖E₄ τ ^ 2 * E₆ τ‖ * (2 ^ 40 * 4)
  have hk14 : 0 ≤ k14 := by positivity
  have t1 : ‖a * K12 τ w‖ ≤ ‖a‖ * (‖ModularForm.discriminant τ‖ *
      (400 ^ 2 * 800 * (2 ^ 40) ^ 2 * 4)) * E := by
    rw [norm_mul, mul_assoc]; gcongr
  have t2 : ‖b * (E2 w * K14 τ w)‖ ≤ ‖b‖ * (40 * k14) * E := by
    have h : ‖E2 w‖ * ‖K14 τ w‖ ≤ 40 * k14 * E :=
      (mul_le_mul b2 h14 (norm_nonneg _) (by norm_num)).trans
        (le_mul_of_one_le_right (by positivity) he1)
    rw [norm_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have t3 : ‖c * K14 τ w‖ ≤ ‖c‖ * k14 * E := by
    rw [norm_mul, mul_assoc]; gcongr
    exact h14.trans (le_mul_of_one_le_right hk14 he1)
  have t4 : ‖d * (E2 w * (ModularForm.discriminant w)⁻¹)‖ ≤ ‖d‖ * (40 * 2 ^ 40) * E := by
    have h : ‖E2 w‖ * ‖(ModularForm.discriminant w)⁻¹‖ ≤ 40 * 2 ^ 40 * E := by
      have := mul_le_mul b2 hD (norm_nonneg _) (by norm_num)
      linarith
    rw [norm_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have t5 : ‖e * (ModularForm.discriminant w)⁻¹‖ ≤ ‖e‖ * 2 ^ 40 * E := by
    rw [norm_mul, mul_assoc]; gcongr
  calc _ ≤ ‖a * K12 τ w‖ + ‖b * (E2 w * K14 τ w)‖ + ‖c * K14 τ w‖ +
        ‖d * (E2 w * (ModularForm.discriminant w)⁻¹)‖ + ‖e * (ModularForm.discriminant w)⁻¹‖ := by
        refine (norm_add_le _ _).trans ?_; gcongr
        refine (norm_add_le _ _).trans ?_; gcongr
        refine (norm_add_le _ _).trans ?_; gcongr
        exact norm_add_le _ _
    _ ≤ _ := by linarith

private lemma g3PlusP1_eq_comb (τ w : ℍ) :
    g3PlusP1 τ w = (2 + (2 * π * I / 3) * (τ : ℂ) * E2 τ) * K12 τ w +
      (-(2 * π * I / 3) * (τ : ℂ)) * (E2 w * K14 τ w) + 0 * K14 τ w +
      ((π * I * (τ : ℂ) * Xc τ + 6 * Yc τ) / 432) *
        (E2 w * (ModularForm.discriminant w)⁻¹) + 0 * (ModularForm.discriminant w)⁻¹ := by
  have hd := disc_ne_zero w
  unfold g3PlusP1; field_simp; ring

private lemma g3PlusP2_eq_comb (τ w : ℍ) :
    g3PlusP2 τ w = 0 * K12 τ w + 0 * (E2 w * K14 τ w) + (-2 * (τ : ℂ)) * K14 τ w +
      0 * (E2 w * (ModularForm.discriminant w)⁻¹) +
      ((τ : ℂ) * Xc τ / 144 - I * Yc τ / (24 * π)) * (ModularForm.discriminant w)⁻¹ := by
  have hd := disc_ne_zero w
  unfold g3PlusP2; field_simp; ring

/-- **Growth of `g3Plus` high up.** For fixed `τ`, `‖g3Plus τ w‖ ≤ C (1 + ‖w‖)² e^{2π Im w}` for
`Im w` large (dimension `24`: the `S`-transformed kernel grows like `1/q_w`). -/
theorem exists_g3Plus_high_bound (τ : ℍ) (hτ : 1 / 2 ≤ τ.im) (hre : |τ.re| ≤ 1) :
    ∃ C Y₀ : ℝ, 0 ≤ C ∧ 1 / 2 ≤ Y₀ ∧ ∀ w : ℍ, Y₀ ≤ w.im →
      ‖g3Plus τ w‖ ≤ C * (1 + ‖(w : ℂ)‖) ^ 2 * Real.exp (2 * π * w.im) := by
  obtain ⟨Y, hY, hJ⟩ := exists_jInv_sub_lower_w τ
  obtain ⟨Cφ, hCφ, hφ⟩ := kernel_plus_bounds_of_jInv_bound (R := 1) zero_le_one
    (by norm_num : (0 : ℝ) < 1 / 8)
  set k1 : ℝ := ‖2 + (2 * π * I / 3) * (τ : ℂ) * E2 τ‖ *
      (‖ModularForm.discriminant τ‖ * (400 ^ 2 * 800 * (2 ^ 40) ^ 2 * 4)) +
    ‖-(2 * π * I / 3) * (τ : ℂ)‖ * (40 * (‖E₄ τ ^ 2 * E₆ τ‖ * (2 ^ 40 * 4))) +
    ‖(0 : ℂ)‖ * (‖E₄ τ ^ 2 * E₆ τ‖ * (2 ^ 40 * 4)) +
    ‖(π * I * (τ : ℂ) * Xc τ + 6 * Yc τ) / 432‖ * (40 * 2 ^ 40) + ‖(0 : ℂ)‖ * 2 ^ 40
  set k2 : ℝ := ‖(0 : ℂ)‖ * (‖ModularForm.discriminant τ‖ * (400 ^ 2 * 800 * (2 ^ 40) ^ 2 * 4)) +
    ‖(0 : ℂ)‖ * (40 * (‖E₄ τ ^ 2 * E₆ τ‖ * (2 ^ 40 * 4))) +
    ‖-2 * (τ : ℂ)‖ * (‖E₄ τ ^ 2 * E₆ τ‖ * (2 ^ 40 * 4)) +
    ‖(0 : ℂ)‖ * (40 * 2 ^ 40) +
    ‖(τ : ℂ) * Xc τ / 144 - I * Yc τ / (24 * π)‖ * 2 ^ 40
  have hk1 : 0 ≤ k1 := by positivity
  have hk2 : 0 ≤ k2 := by positivity
  refine ⟨Cφ + k1 + k2, max Y τ.im, by positivity, le_max_of_le_left hY, fun w hw => ?_⟩
  have hwY : Y ≤ w.im := le_of_max_le_left hw
  have hwτ : τ.im ≤ w.im := le_of_max_le_right hw
  have hw2 : 1 / 2 ≤ w.im := hY.trans hwY
  have hJw := hJ w hwY
  set E := Real.exp (2 * π * w.im)
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hEτ : Real.exp (2 * π * τ.im) ≤ E := Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have hden : (1 / 8 : ℝ) * (Real.exp (2 * π * τ.im) + E) ≤ ‖jInv τ - jInv w‖ := by linarith
  have hφw := (hφ τ w hτ hw2 hre hden).2.2
  have hφ' : ‖PhiPlus τ w‖ ≤ Cφ := hφw.trans (mul_le_of_le_one_right hCφ.le
    (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, w.im_pos])))
  have hP1 : ‖g3PlusP1 τ w‖ ≤ k1 * E := by
    rw [g3PlusP1_eq_comb]; exact norm_comb_high hw2 hJw _ _ _ _ _
  have hP2 : ‖g3PlusP2 τ w‖ ≤ k2 * E := by
    rw [g3PlusP2_eq_comb]; exact norm_comb_high hw2 hJw _ _ _ _ _
  set r := ‖(w : ℂ)‖
  have hr : 0 ≤ r := norm_nonneg _
  rw [g3Plus_eq_quad]
  calc ‖(w : ℂ) ^ 2 * PhiPlus τ w + (w : ℂ) * g3PlusP1 τ w + g3PlusP2 τ w‖
      ≤ r ^ 2 * Cφ + r * (k1 * E) + k2 * E := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        · refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_pow]
          gcongr
    _ ≤ (Cφ + k1 + k2) * (1 + r) ^ 2 * E := by
        have h1 : r ^ 2 ≤ (1 + r) ^ 2 := by nlinarith
        have h2 : r ≤ (1 + r) ^ 2 := by nlinarith
        have h3 : 1 ≤ (1 + r) ^ 2 := by nlinarith
        have hCφ0 := hCφ.le
        nlinarith [mul_le_mul h1 hE1 zero_le_one (by positivity : (0:ℝ) ≤ (1 + r) ^ 2),
          mul_le_mul_of_nonneg_right h2 (by positivity : (0:ℝ) ≤ E),
          mul_le_mul_of_nonneg_right h3 (by positivity : (0:ℝ) ≤ E)]


private lemma norm_invs_high {τ w : ℍ} (hw : 1 / 2 ≤ w.im)
    (hJ : (1 / 4 : ℝ) * Real.exp (2 * π * w.im) ≤ ‖jInv τ - jInv w‖) :
    ‖(ModularForm.discriminant w)⁻¹‖ ≤ 2 ^ 40 * Real.exp (2 * π * w.im) ∧
      ‖(jInv τ - jInv w)⁻¹‖ ≤ 4 * Real.exp (-2 * π * w.im) := by
  have hD := (norm_discriminant_bounds_of_half_le hw).1
  have hee := exp_two_pi_mul_inv w.im
  have he := Real.exp_pos (2 * π * w.im)
  have he' := Real.exp_pos (-2 * π * w.im)
  have hDpos : 0 < ‖ModularForm.discriminant w‖ := lt_of_lt_of_le (by positivity) hD
  have hJpos : 0 < ‖jInv τ - jInv w‖ := lt_of_lt_of_le (by positivity) hJ
  constructor
  · rw [norm_inv, inv_le_iff_one_le_mul₀ hDpos]
    calc (1 : ℝ) = 2 ^ 40 * Real.exp (2 * π * w.im) *
          ((1 / 2 ^ 40) * Real.exp (-2 * π * w.im)) := by
          linear_combination -hee
      _ ≤ _ := by gcongr
  · rw [norm_inv, inv_le_iff_one_le_mul₀ hJpos]
    calc (1 : ℝ) = 4 * Real.exp (-2 * π * w.im) * ((1 / 4) * Real.exp (2 * π * w.im)) := by
          linear_combination -hee
      _ ≤ _ := by gcongr

private lemma g3Minus_eq_comb (τ w : ℍ) (hne : jInv τ ≠ jInv w) :
    g3Minus τ w = I / (1728 * π) *
      ((-2 * 1728 * ModularForm.discriminant τ) *
          (mc0 w * ((ModularForm.discriminant w)⁻¹ * (jInv τ - jInv w)⁻¹)) +
        (E₄ τ * E₆ τ * psi2 τ * jInv τ + E₄ τ ^ 2 * psi4 τ * (1728 - jInv τ)) *
          (mc1 w * ((ModularForm.discriminant w)⁻¹ * (jInv τ - jInv w)⁻¹)) +
        (-(E₄ τ * E₆ τ * psi2 τ) + E₄ τ ^ 2 * psi4 τ) *
          (mc2 w * ((ModularForm.discriminant w)⁻¹ * (jInv τ - jInv w)⁻¹)) +
        (-2 * 1728 * ModularForm.discriminant τ + 2 * (E₄ τ * E₆ τ * psi2 τ) -
          2 * (E₄ τ ^ 2 * psi4 τ)) * (mc1 w * (ModularForm.discriminant w)⁻¹)) := by
  have hd := disc_ne_zero w
  have hJ : jInv τ - jInv w ≠ 0 := sub_ne_zero.mpr hne
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [g3Minus_eq]
  unfold minusForm
  field_simp
  ring

/-- **Growth of `g3Minus` high up.** For fixed `τ`, `‖g3Minus τ w‖ ≤ C (1 + ‖w‖)² e^{2π Im w}`
for `Im w` large (in fact `(1 + ‖w‖)¹` suffices; the square matches `exists_g3Plus_high_bound`). -/
theorem exists_g3Minus_high_bound (τ : ℍ) (_hτ : 1 / 2 ≤ τ.im) (_hre : |τ.re| ≤ 1) :
    ∃ C Y₀ : ℝ, 0 ≤ C ∧ 1 / 2 ≤ Y₀ ∧ ∀ w : ℍ, Y₀ ≤ w.im →
      ‖g3Minus τ w‖ ≤ C * (1 + ‖(w : ℂ)‖) ^ 2 * Real.exp (2 * π * w.im) := by
  obtain ⟨Y, hY, hJ⟩ := exists_jInv_sub_lower_w τ
  obtain ⟨CL, hCL, hL⟩ := exists_bound_L_sub_pi_I_mul_of_half_le
  set a0 : ℂ := -2 * 1728 * ModularForm.discriminant τ with ha0
  set a1 : ℂ := E₄ τ * E₆ τ * psi2 τ * jInv τ + E₄ τ ^ 2 * psi4 τ * (1728 - jInv τ) with ha1
  set a2 : ℂ := -(E₄ τ * E₆ τ * psi2 τ) + E₄ τ ^ 2 * psi4 τ with ha2
  set a3 : ℂ := -2 * 1728 * ModularForm.discriminant τ + 2 * (E₄ τ * E₆ τ * psi2 τ) -
    2 * (E₄ τ ^ 2 * psi4 τ) with ha3
  set k0 : ℝ := 400 ^ 2 * 800 * (CL + π) * (2 ^ 40) ^ 2 * 4
  set k1 : ℝ := 16 * 2 ^ 40 * 4
  set k2 : ℝ := 400 * 800 * (16 ^ 2 + 81 ^ 2) * (2 ^ 40) ^ 2 * 4
  set k3 : ℝ := 16 * 2 ^ 40
  set C : ℝ := ‖I / (1728 * π)‖ * (‖a0‖ * k0 + ‖a1‖ * k1 + ‖a2‖ * k2 + ‖a3‖ * k3)
  refine ⟨C, Y, by positivity, hY, fun w hw => ?_⟩
  have hw2 : 1 / 2 ≤ w.im := hY.trans hw
  have hJw := hJ w hw
  obtain ⟨hDi, hJi⟩ := norm_invs_high hw2 hJw
  obtain ⟨-, b4, b6⟩ := norm_E2_E₄_E₆_le_of_half_le hw2
  have hee := exp_two_pi_mul_inv w.im
  set E := Real.exp (2 * π * w.im)
  set E' := Real.exp (-2 * π * w.im)
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hE'0 : 0 ≤ E' := (Real.exp_pos _).le
  set r := ‖(w : ℂ)‖
  have hr : 0 ≤ r := norm_nonneg _
  have hJne : jInv τ ≠ jInv w := fun h => by
    rw [h, sub_self, norm_zero] at hJw; linarith [Real.exp_pos (2 * π * w.im)]
  have hθ4 : ‖theta4 w ^ 4‖ ≤ 16 := by
    rw [norm_pow]
    have := (norm_theta4_bounds_of_half_le hw2).2
    calc ‖theta4 w‖ ^ 4 ≤ 2 ^ 4 := by gcongr
      _ = 16 := by norm_num
  have hθ3 : ‖theta3 w ^ 4‖ ≤ 16 := by
    rw [norm_pow]
    have := (norm_theta3_bounds_of_half_le hw2).2
    calc ‖theta3 w‖ ^ 4 ≤ 2 ^ 4 := by gcongr
      _ = 16 := by norm_num
  have hθ2 : ‖theta2 w ^ 4‖ ≤ 81 := by
    have := (norm_theta2_pow_four_bounds_of_half_le hw2).2
    have : Real.exp (-π * w.im) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, w.im_pos])
    nlinarith
  have hLw : ‖L w‖ ≤ (CL + π) * (1 + r) := by
    have h := hL w hw2
    have h2 : ‖(π * I * (w : ℂ))‖ = π * r := by
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, mul_one]
    have h3 := norm_le_norm_add_norm_sub' (L w) (π * I * (w : ℂ))
    rw [h2] at h3
    nlinarith [Real.pi_pos]
  have hDJ : ‖(ModularForm.discriminant w)⁻¹ * (jInv τ - jInv w)⁻¹‖ ≤ 2 ^ 40 * 4 := by
    rw [norm_mul]
    calc _ ≤ (2 ^ 40 * E) * (4 * E') := by gcongr
      _ = 2 ^ 40 * 4 := by linear_combination (2 ^ 40 * 4 : ℝ) * hee
  have t0 : ‖mc0 w * ((ModularForm.discriminant w)⁻¹ * (jInv τ - jInv w)⁻¹)‖ ≤
      k0 * (1 + r) * E := by
    have : mc0 w * ((ModularForm.discriminant w)⁻¹ * (jInv τ - jInv w)⁻¹) =
        E₄ w ^ 2 * E₆ w * L w * (ModularForm.discriminant w)⁻¹ ^ 2 * (jInv τ - jInv w)⁻¹ := by
      unfold mc0; rw [div_eq_mul_inv]; ring
    rw [this, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    calc ‖E₄ w‖ ^ 2 * ‖E₆ w‖ * ‖L w‖ * ‖(ModularForm.discriminant w)⁻¹‖ ^ 2 *
          ‖(jInv τ - jInv w)⁻¹‖
        ≤ 400 ^ 2 * 800 * ((CL + π) * (1 + r)) * (2 ^ 40 * E) ^ 2 * (4 * E') := by gcongr
      _ = k0 * (1 + r) * E := by
        linear_combination (400 ^ 2 * 800 * (CL + π) * (1 + r) * (2 ^ 40) ^ 2 * 4 * E) * hee
  have t1 : ‖mc1 w * ((ModularForm.discriminant w)⁻¹ * (jInv τ - jInv w)⁻¹)‖ ≤
      k1 * (1 + r) * E := by
    rw [norm_mul]; unfold mc1
    calc ‖theta4 w ^ 4‖ * ‖(ModularForm.discriminant w)⁻¹ * (jInv τ - jInv w)⁻¹‖
        ≤ 16 * (2 ^ 40 * 4) := by gcongr
      _ ≤ k1 * (1 + r) * E := by
        have : (1 : ℝ) ≤ (1 + r) * E := by nlinarith
        nlinarith
  have t2 : ‖mc2 w * ((ModularForm.discriminant w)⁻¹ * (jInv τ - jInv w)⁻¹)‖ ≤
      k2 * (1 + r) * E := by
    have : mc2 w * ((ModularForm.discriminant w)⁻¹ * (jInv τ - jInv w)⁻¹) =
        E₄ w * E₆ w * ((theta3 w ^ 4) ^ 2 - (theta2 w ^ 4) ^ 2) *
          (ModularForm.discriminant w)⁻¹ ^ 2 * (jInv τ - jInv w)⁻¹ := by
      unfold mc2; rw [div_eq_mul_inv]; ring
    have hθ : ‖(theta3 w ^ 4) ^ 2 - (theta2 w ^ 4) ^ 2‖ ≤ 16 ^ 2 + 81 ^ 2 := by
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖(theta3 w ^ 4) ^ 2‖ ≤ 16 ^ 2 := by
        rw [norm_pow (theta3 w ^ 4)]; exact pow_le_pow_left₀ (norm_nonneg _) hθ3 2
      have h2 : ‖(theta2 w ^ 4) ^ 2‖ ≤ 81 ^ 2 := by
        rw [norm_pow (theta2 w ^ 4)]; exact pow_le_pow_left₀ (norm_nonneg _) hθ2 2
      linarith
    rw [this, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
    calc ‖E₄ w‖ * ‖E₆ w‖ * ‖(theta3 w ^ 4) ^ 2 - (theta2 w ^ 4) ^ 2‖ *
          ‖(ModularForm.discriminant w)⁻¹‖ ^ 2 * ‖(jInv τ - jInv w)⁻¹‖
        ≤ 400 * 800 * (16 ^ 2 + 81 ^ 2) * (2 ^ 40 * E) ^ 2 * (4 * E') := by gcongr
      _ = k2 * E := by
        linear_combination (400 * 800 * (16 ^ 2 + 81 ^ 2) * (2 ^ 40) ^ 2 * 4 * E) * hee
      _ ≤ k2 * (1 + r) * E := by
        have : 0 ≤ k2 * E := by positivity
        nlinarith
  have t3 : ‖mc1 w * (ModularForm.discriminant w)⁻¹‖ ≤ k3 * (1 + r) * E := by
    rw [norm_mul]; unfold mc1
    calc ‖theta4 w ^ 4‖ * ‖(ModularForm.discriminant w)⁻¹‖ ≤ 16 * (2 ^ 40 * E) := by gcongr
      _ ≤ k3 * (1 + r) * E := by
        have : 0 ≤ 16 * 2 ^ 40 * E := by positivity
        nlinarith
  rw [g3Minus_eq_comb τ w hJne, norm_mul, ← ha3, ← ha1, ← ha2, ← ha0]
  have hCdef : C = ‖I / (1728 * π)‖ * (‖a0‖ * k0 + ‖a1‖ * k1 + ‖a2‖ * k2 + ‖a3‖ * k3) := rfl
  have hS0 : 0 ≤ ‖a0‖ * k0 + ‖a1‖ * k1 + ‖a2‖ * k2 + ‖a3‖ * k3 := by positivity
  clear_value a0 a1 a2 a3 k0 k1 k2 k3 C E E' r
  generalize mc0 w * ((ModularForm.discriminant w)⁻¹ * (jInv τ - jInv w)⁻¹) = X0 at t0 ⊢
  generalize mc1 w * ((ModularForm.discriminant w)⁻¹ * (jInv τ - jInv w)⁻¹) = X1 at t1 ⊢
  generalize mc2 w * ((ModularForm.discriminant w)⁻¹ * (jInv τ - jInv w)⁻¹) = X2 at t2 ⊢
  generalize mc1 w * (ModularForm.discriminant w)⁻¹ = X3 at t3 ⊢
  have hsum : ‖a0 * X0 + a1 * X1 + a2 * X2 + a3 * X3‖ ≤
      (‖a0‖ * k0 + ‖a1‖ * k1 + ‖a2‖ * k2 + ‖a3‖ * k3) * ((1 + r) * E) := by
    have n1 := norm_add_le (a0 * X0 + a1 * X1 + a2 * X2) (a3 * X3)
    have n2 := norm_add_le (a0 * X0 + a1 * X1) (a2 * X2)
    have n3 := norm_add_le (a0 * X0) (a1 * X1)
    simp only [norm_mul] at n1 n2 n3
    have := mul_le_mul_of_nonneg_left t0 (norm_nonneg a0)
    have := mul_le_mul_of_nonneg_left t1 (norm_nonneg a1)
    have := mul_le_mul_of_nonneg_left t2 (norm_nonneg a2)
    have := mul_le_mul_of_nonneg_left t3 (norm_nonneg a3)
    linarith
  have hsq : (1 + r) * E ≤ (1 + r) ^ 2 * E := by
    have : 0 ≤ r * (1 + r) * E := by positivity
    nlinarith
  calc ‖I / (1728 * π)‖ * ‖a0 * X0 + a1 * X1 + a2 * X2 + a3 * X3‖
      ≤ ‖I / (1728 * π)‖ *
        ((‖a0‖ * k0 + ‖a1‖ * k1 + ‖a2‖ * k2 + ‖a3‖ * k3) * ((1 + r) ^ 2 * E)) :=
        mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left hsq hS0))
          (norm_nonneg _)
    _ = C * (1 + r) ^ 2 * E := by rw [hCdef]; ring


/-! #### Uniform `O(q_τ)` bounds for the `τ`-factors of the minus sector

With `a = θ₂⁴`, `b = θ₄⁴` (so `θ₃⁴ = a + b` and `E₄ = a² + ab + b²`) the theta-polynomial parts
factor with a power of `a = O(e^{-π Im τ})`; the logarithm enters only through `L(τ) - πiτ`
(bounded) and `L_S + λ + λ²/2 = O(λ³)`. -/

lemma theta3_pow_four_ab (τ : ℍ) : theta3 τ ^ 4 = theta2 τ ^ 4 + theta4 τ ^ 4 :=
  jacobi_abstruse_identity τ

lemma E₄_ab (τ : ℍ) :
    E₄ τ = (theta2 τ ^ 4) ^ 2 + theta2 τ ^ 4 * theta4 τ ^ 4 + (theta4 τ ^ 4) ^ 2 := by
  rw [E₄_eq_theta, show theta3 τ ^ 8 = (theta3 τ ^ 4) ^ 2 by ring, theta3_pow_four_ab]; ring

lemma E₆_ab (τ : ℍ) :
    E₆ τ = (theta2 τ ^ 4 + 2 * theta4 τ ^ 4) * (2 * theta2 τ ^ 4 + theta4 τ ^ 4) *
      (theta4 τ ^ 4 - theta2 τ ^ 4) / 2 := by
  rw [E₆_eq_theta, theta3_pow_four_ab]; ring

lemma disc_ab (τ : ℍ) :
    ModularForm.discriminant τ =
      (theta2 τ ^ 4 * (theta2 τ ^ 4 + theta4 τ ^ 4) * theta4 τ ^ 4) ^ 2 / 256 := by
  rw [discriminant_eq_theta, ← theta3_pow_four_ab]; ring

/-- `Δ ·` the `ψ₄`-free part of `mX` in the `L_S`-row: `-3E₄³ mPls + 1728 Δ Q₄ E₄²`. -/
def mZNum (τ : ℍ) : ℂ :=
  -3 * (E₄ τ ^ 3 * mPls τ) + 1728 * (ModularForm.discriminant τ * (mQ4 τ * E₄ τ ^ 2))

/-- `(θ₃⁴)² ((-λ - λ²/2) mZNum - 3456 E₄³ Δ)`. -/
def mBr (τ : ℍ) : ℂ :=
  (-(theta2 τ ^ 4 * theta3 τ ^ 4) - (theta2 τ ^ 4) ^ 2 / 2) * mZNum τ -
    3456 * E₄ τ ^ 3 * ModularForm.discriminant τ * (theta3 τ ^ 4) ^ 2

lemma mPell_fac (τ : ℍ) :
    mPell τ = 9 / 2 * (theta2 τ ^ 4) ^ 2 * theta4 τ ^ 4 * (theta2 τ ^ 4 + theta4 τ ^ 4) *
      E₄ τ := by
  unfold mPell mP psi4B psi2B
  rw [E₆_ab, E₄_ab, theta3_pow_four_ab]; ring

lemma mPls_fac (τ : ℍ) :
    mPls τ = 9 / 2 * theta2 τ ^ 4 * (theta4 τ ^ 4) ^ 2 * (theta2 τ ^ 4 + theta4 τ ^ 4) *
      E₄ τ := by
  unfold mPls mQ4
  rw [E₆_ab, E₄_ab, theta3_pow_four_ab]; ring

lemma mXBNum_fac (τ : ℍ) :
    mXBNum τ = -27 / 4 * (theta2 τ ^ 4) ^ 4 * theta4 τ ^ 4 * (theta2 τ ^ 4 + theta4 τ ^ 4) *
      E₄ τ ^ 2 * (2 * (theta2 τ ^ 4) ^ 2 + 5 * theta2 τ ^ 4 * theta4 τ ^ 4 +
        5 * (theta4 τ ^ 4) ^ 2) := by
  unfold mXBNum
  rw [mPell_fac, psi4B, disc_ab, E₄_ab, theta3_pow_four_ab]; ring

lemma mZNum_fac (τ : ℍ) :
    mZNum τ = -27 / 4 * theta2 τ ^ 4 * (theta4 τ ^ 4) ^ 4 * (theta2 τ ^ 4 + theta4 τ ^ 4) *
      E₄ τ ^ 2 * (5 * (theta2 τ ^ 4) ^ 2 + 5 * theta2 τ ^ 4 * theta4 τ ^ 4 +
        2 * (theta4 τ ^ 4) ^ 2) := by
  unfold mZNum
  rw [mPls_fac, mQ4, disc_ab, E₄_ab, theta3_pow_four_ab]; ring

lemma mBr_fac (τ : ℍ) :
    mBr τ = -27 / 8 * (theta2 τ ^ 4) ^ 4 * (theta4 τ ^ 4) ^ 2 *
      (theta2 τ ^ 4 + theta4 τ ^ 4) * (theta2 τ ^ 4 + 3 * theta4 τ ^ 4) *
      (2 * theta2 τ ^ 4 + theta4 τ ^ 4) ^ 2 * E₄ τ ^ 2 := by
  unfold mBr
  rw [mZNum_fac, disc_ab, E₄_ab, theta3_pow_four_ab]; ring

lemma mX_A_mul_disc (τ : ℍ) (h3 : theta3 τ ≠ 0) :
    mX 1 (psi2A τ) (psi4A τ) τ * ModularForm.discriminant τ =
      ellT τ * mXBNum τ + (L_S τ + lambda τ + lambda τ ^ 2 / 2) * mZNum τ +
        mBr τ / (theta3 τ ^ 4) ^ 2 := by
  have hd := ModularForm.discriminant_ne_zero τ
  have h34 : theta3 τ ^ 4 ≠ 0 := pow_ne_zero _ h3
  rw [mX_A_eq, psi4A_eq]
  unfold mBr mXBNum mZNum lambda jInv
  field_simp
  ring

/-- `L_S + λ + λ²/2 = O(x³)`. -/
lemma xJet_L_S_sub : XJet (fun z => L_S z + lambda z + lambda z ^ 2 / 2) 0 0 0 := by
  have hQ : XJet (fun z => -lambda z - lambda z ^ 2 / 2) 0 (-16) 0 :=
    ((xJet_lambda.neg.sub (xJet_lambda.sq.const_mul (1 / 2))).congr_fun fun z => by ring)
      |>.congr_abc (by norm_num) (by norm_num) (by norm_num)
  exact ((xJet_L_S.sub hQ).congr_fun fun z => by ring).congr_abc (by norm_num) (by norm_num)
    (by norm_num)

private lemma norm_quad_le {a b : ℂ} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) (p q r : ℂ) :
    ‖p * a ^ 2 + q * a * b + r * b ^ 2‖ ≤ ‖p‖ * A ^ 2 + ‖q‖ * A * B + ‖r‖ * B ^ 2 := by
  have hA : 0 ≤ A := (norm_nonneg _).trans ha
  have hB : 0 ≤ B := (norm_nonneg _).trans hb
  refine norm_add₃_le.trans ?_
  simp only [norm_mul, norm_pow]
  gcongr

private lemma theta_ab_bounds {τ : ℍ} (hτ : 1 / 2 ≤ τ.im) :
    ‖theta2 τ ^ 4‖ ≤ 81 * ‖xn τ‖ ∧ ‖theta2 τ ^ 4‖ ≤ 81 ∧ ‖theta4 τ ^ 4‖ ≤ 16 ∧
      ‖theta2 τ ^ 4 + theta4 τ ^ 4‖ ≤ 16 ∧ (1 / 4 : ℝ) ^ 4 ≤ ‖theta3 τ ^ 4‖ := by
  have h2 := (norm_theta2_pow_four_bounds_of_half_le hτ).2
  rw [← norm_xn] at h2
  have hx := norm_xn_le_one hτ
  obtain ⟨h3lo, h3hi⟩ := norm_theta3_bounds_of_half_le hτ
  have h4hi := (norm_theta4_bounds_of_half_le hτ).2
  refine ⟨h2, by nlinarith [norm_nonneg (xn τ)], ?_, ?_, ?_⟩
  · rw [norm_pow]; calc ‖theta4 τ‖ ^ 4 ≤ 2 ^ 4 := by gcongr
      _ = 16 := by norm_num
  · rw [← theta3_pow_four_ab, norm_pow]; calc ‖theta3 τ‖ ^ 4 ≤ 2 ^ 4 := by gcongr
      _ = 16 := by norm_num
  · rw [norm_pow]; gcongr

/-- Bounds for the theta-polynomial pieces of the minus-sector `τ`-factors. -/
theorem exists_bound_tau_pieces :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ : ℍ, 1 / 2 ≤ τ.im →
      ‖mPell τ‖ ≤ K * ‖xn τ‖ ^ 2 ∧ ‖mPls τ‖ ≤ K * ‖xn τ‖ ∧ ‖mXBNum τ‖ ≤ K * ‖xn τ‖ ^ 4 ∧
        ‖mZNum τ‖ ≤ K * ‖xn τ‖ ∧ ‖mBr τ‖ ≤ K * ‖xn τ‖ ^ 4 := by
  set Q1 : ℝ := 2 * 81 ^ 2 + 5 * 81 * 16 + 5 * 16 ^ 2
  set Q2 : ℝ := 5 * 81 ^ 2 + 5 * 81 * 16 + 2 * 16 ^ 2
  set k1 : ℝ := 9 / 2 * 81 ^ 2 * 16 * 16 * 400
  set k2 : ℝ := 9 / 2 * 81 * 16 ^ 2 * 16 * 400
  set k3 : ℝ := 27 / 4 * 81 ^ 4 * 16 * 16 * 400 ^ 2 * Q1
  set k4 : ℝ := 27 / 4 * 81 * 16 ^ 4 * 16 * 400 ^ 2 * Q2
  set k5 : ℝ := 27 / 8 * 81 ^ 4 * 16 ^ 2 * 16 * (81 + 3 * 16) * (2 * 81 + 16) ^ 2 * 400 ^ 2
  refine ⟨k1 + k2 + k3 + k4 + k5, by positivity, fun τ hτ => ?_⟩
  obtain ⟨ha, ha1, hb, hab, -⟩ := theta_ab_bounds hτ
  obtain ⟨-, h4, -⟩ := norm_E2_E₄_E₆_le_of_half_le hτ
  have f1 := mPell_fac τ
  have f2 := mPls_fac τ
  have f3 := mXBNum_fac τ
  have f4 := mZNum_fac τ
  have f5 := mBr_fac τ
  generalize theta2 τ ^ 4 = a at f1 f2 f3 f4 f5 ha ha1 hab
  generalize theta4 τ ^ 4 = b at f1 f2 f3 f4 f5 hb hab
  set x := ‖xn τ‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hk1 : 0 ≤ k1 := by positivity
  have hk2 : 0 ≤ k2 := by positivity
  have hk3 : 0 ≤ k3 := by positivity
  have hk4 : 0 ≤ k4 := by positivity
  have hk5 : 0 ≤ k5 := by positivity
  have nQ1 : ‖2 * a ^ 2 + 5 * a * b + 5 * b ^ 2‖ ≤ Q1 := by
    have := norm_quad_le ha1 hb 2 5 5
    simp only [Complex.norm_ofNat] at this; linarith
  have nQ2 : ‖5 * a ^ 2 + 5 * a * b + 2 * b ^ 2‖ ≤ Q2 := by
    have := norm_quad_le ha1 hb 5 5 2
    simp only [Complex.norm_ofNat] at this; linarith
  have nA3 : ‖a + 3 * b‖ ≤ 81 + 3 * 16 := by
    refine (norm_add_le _ _).trans ?_; rw [norm_mul, Complex.norm_ofNat]; linarith
  have nA2 : ‖2 * a + b‖ ≤ 2 * 81 + 16 := by
    refine (norm_add_le _ _).trans ?_; rw [norm_mul, Complex.norm_ofNat]; linarith
  have e1 : ‖mPell τ‖ ≤ k1 * x ^ 2 := by
    rw [f1]; simp only [norm_mul, norm_pow, norm_div, Complex.norm_ofNat]
    calc 9 / 2 * ‖a‖ ^ 2 * ‖b‖ * ‖a + b‖ * ‖E₄ τ‖ ≤ 9 / 2 * (81 * x) ^ 2 * 16 * 16 * 400 := by
          gcongr
      _ = k1 * x ^ 2 := by ring
  have e2 : ‖mPls τ‖ ≤ k2 * x := by
    rw [f2]; simp only [norm_mul, norm_pow, norm_div, Complex.norm_ofNat]
    calc 9 / 2 * ‖a‖ * ‖b‖ ^ 2 * ‖a + b‖ * ‖E₄ τ‖ ≤ 9 / 2 * (81 * x) * 16 ^ 2 * 16 * 400 := by
          gcongr
      _ = k2 * x := by ring
  have e3 : ‖mXBNum τ‖ ≤ k3 * x ^ 4 := by
    rw [f3]; simp only [norm_mul, norm_pow, norm_div, norm_neg, Complex.norm_ofNat]
    calc 27 / 4 * ‖a‖ ^ 4 * ‖b‖ * ‖a + b‖ * ‖E₄ τ‖ ^ 2 * ‖2 * a ^ 2 + 5 * a * b + 5 * b ^ 2‖
        ≤ 27 / 4 * (81 * x) ^ 4 * 16 * 16 * 400 ^ 2 * Q1 := by gcongr
      _ = k3 * x ^ 4 := by ring
  have e4 : ‖mZNum τ‖ ≤ k4 * x := by
    rw [f4]; simp only [norm_mul, norm_pow, norm_div, norm_neg, Complex.norm_ofNat]
    calc 27 / 4 * ‖a‖ * ‖b‖ ^ 4 * ‖a + b‖ * ‖E₄ τ‖ ^ 2 * ‖5 * a ^ 2 + 5 * a * b + 2 * b ^ 2‖
        ≤ 27 / 4 * (81 * x) * 16 ^ 4 * 16 * 400 ^ 2 * Q2 := by gcongr
      _ = k4 * x := by ring
  have e5 : ‖mBr τ‖ ≤ k5 * x ^ 4 := by
    rw [f5]; simp only [norm_mul, norm_pow, norm_div, norm_neg, Complex.norm_ofNat]
    calc 27 / 8 * ‖a‖ ^ 4 * ‖b‖ ^ 2 * ‖a + b‖ * ‖a + 3 * b‖ * ‖2 * a + b‖ ^ 2 * ‖E₄ τ‖ ^ 2
        ≤ 27 / 8 * (81 * x) ^ 4 * 16 ^ 2 * 16 * (81 + 3 * 16) * (2 * 81 + 16) ^ 2 * 400 ^ 2 := by
          gcongr
      _ = k5 * x ^ 4 := by ring
  have hx2 := sq_nonneg x
  have hx4 : 0 ≤ x ^ 4 := by positivity
  refine ⟨e1.trans ?_, e2.trans ?_, e3.trans ?_, e4.trans ?_, e5.trans ?_⟩ <;>
    · gcongr; linarith

private lemma norm_qn_eq_xn_sq (z : ℍ) : ‖qn z‖ = ‖xn z‖ ^ 2 := by
  rw [qn_eq_xn_sq, norm_pow]

/-- Division by `Δ` costs `‖xn‖⁻²`. -/
private lemma norm_div_disc_le_xn {N : ℂ} {K : ℝ} {τ : ℍ} (hτ : 1 / 2 ≤ τ.im)
    (hK : 0 ≤ K) (hN : ‖N‖ ≤ K * ‖xn τ‖ ^ 4) :
    ‖N / ModularForm.discriminant τ‖ ≤ K * 2 ^ 40 * ‖xn τ‖ ^ 2 := by
  have hd := norm_disc_ge τ hτ
  rw [norm_qn_eq_xn_sq] at hd
  have hx := norm_xn_pos τ
  have hD : 0 < ‖ModularForm.discriminant τ‖ := lt_of_lt_of_le (by positivity) hd
  rw [norm_div, div_le_iff₀ hD]
  calc ‖N‖ ≤ K * ‖xn τ‖ ^ 4 := hN
    _ = K * 2 ^ 40 * ‖xn τ‖ ^ 2 * ((1 / 2 ^ 40) * ‖xn τ‖ ^ 2) := by ring
    _ ≤ K * 2 ^ 40 * ‖xn τ‖ ^ 2 * ‖ModularForm.discriminant τ‖ := by
        gcongr

/-- **The minus-sector `τ`-factors are `O(q_τ)`**, uniformly on `{Im τ ≥ 1/2}`, in both rows. -/
theorem exists_q_bound_minus_tau_factors :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℍ, 1 / 2 ≤ τ.im →
      ‖mP (psi2A τ) (psi4A τ) τ‖ ≤ M * ‖qn τ‖ ∧ ‖mX 1 (psi2A τ) (psi4A τ) τ‖ ≤ M * ‖qn τ‖ ∧
        ‖mP (psi2B τ) (psi4B τ) τ‖ ≤ M * ‖qn τ‖ ∧
          ‖mX 0 (psi2B τ) (psi4B τ) τ‖ ≤ M * ‖qn τ‖ := by
  obtain ⟨K, hK, hpieces⟩ := exists_bound_tau_pieces
  obtain ⟨Cl, hCl, hl⟩ := exists_bound_L_sub_pi_I_mul_of_half_le
  obtain ⟨CJ, hCJ, hJ3⟩ := xJet_L_S_sub.bound_x3
  set MA : ℝ := Cl * K + 81 * K
  set MXA : ℝ := (Cl * K + CJ * K + K * 4 ^ 8) * 2 ^ 40
  refine ⟨MA + MXA + K + K * 2 ^ 40, by positivity, fun τ hτ => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5⟩ := hpieces τ hτ
  obtain ⟨-, -, -, -, h3lo⟩ := theta_ab_bounds hτ
  rw [norm_qn_eq_xn_sq]
  set x := ‖xn τ‖ with hxdef
  have hx0 : 0 ≤ x := norm_nonneg _
  have hx1 : x ≤ 1 := norm_xn_le_one hτ
  have hLS : ‖L_S τ‖ ≤ 81 * x := by
    have := norm_L_S_le_of_half_le hτ; rwa [← norm_xn] at this
  have hell : ‖ellT τ‖ ≤ Cl := hl τ hτ
  have hJ := hJ3 τ hτ
  have h3ne : theta3 τ ≠ 0 := fun h => by
    rw [h] at h3lo; norm_num at h3lo
  have hinv : ‖((theta3 τ ^ 4) ^ 2)⁻¹‖ ≤ 4 ^ 8 := by
    rw [norm_inv, norm_pow]
    have hpos : 0 < ‖theta3 τ ^ 4‖ ^ 2 := by positivity
    rw [inv_le_iff_one_le_mul₀ hpos]
    calc (1 : ℝ) = 4 ^ 8 * ((1 / 4) ^ 4) ^ 2 := by norm_num
      _ ≤ 4 ^ 8 * ‖theta3 τ ^ 4‖ ^ 2 := by gcongr
  -- the four factors
  have hPB : ‖mP (psi2B τ) (psi4B τ) τ‖ ≤ K * x ^ 2 := e1
  have hXB : ‖mX 0 (psi2B τ) (psi4B τ) τ‖ ≤ K * 2 ^ 40 * x ^ 2 := by
    rw [mX_B_eq, pow_one]; exact norm_div_disc_le_xn hτ hK e3
  have hPA : ‖mP (psi2A τ) (psi4A τ) τ‖ ≤ MA * x ^ 2 := by
    rw [mP_A_eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have a1 := mul_le_mul hell e1 (norm_nonneg _) hCl.le
    have a2 := mul_le_mul hLS e2 (norm_nonneg _) (by positivity)
    nlinarith
  have hXA : ‖mX 1 (psi2A τ) (psi4A τ) τ‖ ≤ MXA * x ^ 2 := by
    have hmul := mX_A_mul_disc τ h3ne
    have hd := disc_ne_zero τ
    have heq : mX 1 (psi2A τ) (psi4A τ) τ = (ellT τ * mXBNum τ +
        (L_S τ + lambda τ + lambda τ ^ 2 / 2) * mZNum τ + mBr τ / (theta3 τ ^ 4) ^ 2) /
          ModularForm.discriminant τ := by
      rw [← hmul]; field_simp
    rw [heq]
    refine norm_div_disc_le_xn hτ (by positivity) ?_
    refine norm_add₃_le.trans ?_
    rw [← hxdef] at hJ
    have a1 : ‖ellT τ * mXBNum τ‖ ≤ Cl * (K * x ^ 4) := by
      rw [norm_mul]; exact mul_le_mul hell e3 (norm_nonneg _) hCl.le
    have a2 : ‖(L_S τ + lambda τ + lambda τ ^ 2 / 2) * mZNum τ‖ ≤ CJ * x ^ 3 * (K * x) := by
      rw [norm_mul]; exact mul_le_mul hJ e4 (norm_nonneg _) (by positivity)
    have a3 : ‖mBr τ / (theta3 τ ^ 4) ^ 2‖ ≤ K * x ^ 4 * 4 ^ 8 := by
      rw [div_eq_mul_inv, norm_mul]; exact mul_le_mul e5 hinv (norm_nonneg _) (by positivity)
    rw [← hxdef]
    refine (add_le_add_three a1 a2 a3).trans (le_of_eq ?_)
    ring
  have hx2 := sq_nonneg x
  have hMA : 0 ≤ MA := by positivity
  have hMXA : 0 ≤ MXA := by positivity
  have hK40 : 0 ≤ K * 2 ^ 40 := by positivity
  refine ⟨hPA.trans ?_, hXA.trans ?_, hPB.trans ?_, hXB.trans ?_⟩ <;>
    · gcongr; linarith

/-! #### Uniform `O(q_τ)` bounds for the `A`/`B` kernels -/

/-- A two-variable function that is `O(q_τ)` uniformly on `{Im τ ≥ 1/2} × {Im z ≥ 1/2}`. -/
def QBdd2 (F : ℍ → ℍ → ℂ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ τ z : ℍ, 1 / 2 ≤ τ.im → 1 / 2 ≤ z.im → ‖F τ z‖ ≤ M * ‖qn τ‖

lemma QBdd2.of_mul {f g : ℍ → ℂ} (hf : QSmall f) (hg : BddH g) :
    QBdd2 fun τ z => f τ * g z := by
  obtain ⟨M, hM, hf⟩ := hf
  obtain ⟨N, hN, hg⟩ := hg
  refine ⟨M * N, by positivity, fun τ z hτ hz => ?_⟩
  rw [norm_mul]
  calc ‖f τ‖ * ‖g z‖ ≤ M * ‖qn τ‖ * N :=
        mul_le_mul (hf τ hτ) (hg z hz) (norm_nonneg _) (by positivity)
    _ = M * N * ‖qn τ‖ := by ring

lemma BddH.neg' {f : ℍ → ℂ} (hf : BddH f) : BddH fun z => -f z :=
  hf.const_mul (-1) fun z => by ring

lemma QBdd2.add {F G : ℍ → ℍ → ℂ} (hF : QBdd2 F) (hG : QBdd2 G) :
    QBdd2 fun τ z => F τ z + G τ z := by
  obtain ⟨M, hM, hF⟩ := hF
  obtain ⟨N, hN, hG⟩ := hG
  refine ⟨M + N, by positivity, fun τ z hτ hz => ?_⟩
  calc ‖F τ z + G τ z‖ ≤ ‖F τ z‖ + ‖G τ z‖ := norm_add_le _ _
    _ ≤ M * ‖qn τ‖ + N * ‖qn τ‖ := add_le_add (hF τ z hτ hz) (hG τ z hτ hz)
    _ = (M + N) * ‖qn τ‖ := by ring

lemma QBdd2.congr {F G : ℍ → ℍ → ℂ} (hF : QBdd2 F) (h : ∀ τ z, F τ z = G τ z) : QBdd2 G := by
  obtain ⟨M, hM, hF⟩ := hF
  exact ⟨M, hM, fun τ z hτ hz => h τ z ▸ hF τ z hτ hz⟩

/-- The numerator of `Ga` is `O(q_τ)` uniformly in `z`. -/
theorem qBdd2_cuspNumGa : QBdd2 cuspNumGa :=
  ((((QBdd2.of_mul qSmall_tFA_sub bddH_omega).add
    (QBdd2.of_mul (QSmall.of_jet ((((cuspJet_E2.mul cuspJet_E₄).mul cuspJet_E₆).sub
      (CuspJet.const 1)).congr_ab (by norm_num) (by norm_num) : CuspJet _ 0 (-288)))
      bddH_zG2)).add
    (QBdd2.of_mul (QSmall.of_jet (((cuspJet_E₄.pow 3).sub (CuspJet.const 1)).congr_ab
      (by norm_num) (by norm_num) : CuspJet _ 0 720)) bddH_zG3)).add
    (QBdd2.of_mul (QSmall.of_jet cuspJet_disc) bddH_zG4)).congr fun τ z => by
      unfold cuspNumGa
      linear_combination -(omega_zG_relA z)

/-- The numerator of `Gb` is `O(q_τ)` uniformly in `z`. -/
theorem qBdd2_cuspNumGb : QBdd2 cuspNumGb :=
  (((((QBdd2.of_mul qSmall_tFB_add bddH_omega).add
    (QBdd2.of_mul (QSmall.of_jet (((((cuspJet_E2.pow 2).mul cuspJet_E₄).mul cuspJet_E₆).sub
      (CuspJet.const 1)).congr_ab (by norm_num) (by norm_num) : CuspJet _ 0 (-312)))
      bddH_zG2.neg')).add
    (QBdd2.of_mul (QSmall.of_jet ((((cuspJet_E2.const_mul 2).mul (cuspJet_E₄.pow 3)).sub
      (CuspJet.const 2)).congr_ab (by norm_num) (by norm_num) : CuspJet _ 0 1392))
      bddH_zG3.neg')).add
    (QBdd2.of_mul (QSmall.of_jet (((cuspJet_E2.const_mul 2).mul cuspJet_disc).congr_ab
      (by norm_num) (by norm_num) : CuspJet _ 0 2)) bddH_zG4.neg')).add
    (QBdd2.of_mul (QSmall.of_jet ((((cuspJet_E₄.pow 2).mul cuspJet_E₆).sub
      (CuspJet.const 1)).congr_ab (by norm_num) (by norm_num) : CuspJet _ 0 (-24)))
      bddH_zG5)).congr fun τ z => by
      unfold cuspNumGb
      linear_combination -(omega_zG_relB z)

private lemma norm_div_mul_le_of_den {N u : ℂ} {c S B : ℝ} (hc : 0 < c) (hS : 0 < S)
    (hu : c * S ≤ ‖u‖) (hN : ‖N‖ ≤ B) : ‖N / u‖ * S ≤ B / c := by
  have hu0 : 0 < ‖u‖ := lt_of_lt_of_le (mul_pos hc hS) hu
  have hB : 0 ≤ B := (norm_nonneg _).trans hN
  rw [norm_div, div_mul_eq_mul_div, div_le_div_iff₀ hu0 hc]
  calc ‖N‖ * S * c = ‖N‖ * (c * S) := by ring
    _ ≤ B * (c * S) := mul_le_mul_of_nonneg_right hN (mul_pos hc hS).le
    _ ≤ B * ‖u‖ := mul_le_mul_of_nonneg_left hu hB

/-- **Uniform `O(q_τ)` bound for the four `A`/`B` kernels** off the `j`-diagonal: with
`S = e^{2π Im τ} + e^{2π Im z}`, `‖K(τ, z)‖ · S ≤ C e^{-2π Im τ} e^{π Im z}`. Since
`S ≥ e^{2π Im z}` this gives `‖K‖ ≤ C e^{-2π Im τ} e^{-π Im z}`, and since `S ≥ e^{2π Im τ}`
it gives `‖K‖ ≤ C e^{-4π Im τ} e^{π Im z}`. -/
theorem exists_kernel_AB_q_bound_of_jInv_bound {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ z : ℍ, 1 / 2 ≤ τ.im → 1 / 2 ≤ z.im →
      c * (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im)) ≤ ‖jInv τ - jInv z‖ →
      ‖APlusKer τ z‖ * (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im)) ≤
          C * Real.exp (-2 * π * τ.im) * Real.exp (π * z.im) ∧
      ‖BPlusKer τ z‖ * (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im)) ≤
          C * Real.exp (-2 * π * τ.im) * Real.exp (π * z.im) ∧
      ‖AMinusKer τ z‖ * (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im)) ≤
          C * Real.exp (-2 * π * τ.im) * Real.exp (π * z.im) ∧
      ‖BMinusKer τ z‖ * (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im)) ≤
          C * Real.exp (-2 * π * τ.im) * Real.exp (π * z.im) := by
  obtain ⟨Ma, hMa, hNa⟩ := qBdd2_cuspNumGa
  obtain ⟨Mb, hMb, hNb⟩ := qBdd2_cuspNumGb
  obtain ⟨Mt, hMt, ht⟩ := exists_q_bound_minus_tau_factors
  obtain ⟨Mw, hMw, hw⟩ := exists_bound_minus_w_factors
  obtain ⟨D, hD, hDb⟩ := QSmall.of_jet cuspJet_disc
  set k := 1 / (1728 * π)
  have hk : ‖-I / (1728 * π : ℂ)‖ = k := by
    rw [norm_div, norm_neg, Complex.norm_I, norm_mul, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_of_nonneg Real.pi_pos.le]
  set KA := Mw * Mt + Mw * Mt + 3456 * D * Mw
  set KB := Mw * Mt + Mw * Mt
  have hk0 : 0 ≤ k := by positivity
  have hKA : 0 ≤ KA := by positivity
  have hKB : 0 ≤ KB := by positivity
  have p1 : 0 ≤ π / 3 * (Ma / c) := mul_nonneg (by positivity) (div_nonneg hMa hc.le)
  have p2 : 0 ≤ π / 18 * (Mb / c) := mul_nonneg (by positivity) (div_nonneg hMb hc.le)
  have p3 : 0 ≤ k * (KA / c) := mul_nonneg hk0 (div_nonneg hKA hc.le)
  have p4 : 0 ≤ k * (KB / c) := mul_nonneg hk0 (div_nonneg hKB hc.le)
  set C0 := π / 3 * (Ma / c) + π / 18 * (Mb / c) + k * (KA / c) + k * (KB / c) + 1 with hC0def
  have hC0 : 0 < C0 := by linarith
  refine ⟨C0, hC0, fun τ z hτ hz hu => ?_⟩
  set S := Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im)
  have hS : 0 < S := by positivity
  have hne : jInv τ ≠ jInv z := fun h => by
    rw [h, sub_self, norm_zero] at hu; linarith [mul_pos hc hS]
  set Q := Real.exp (-2 * π * τ.im)
  have hQ : ‖qn τ‖ = Q := norm_qn τ
  have hQ0 : 0 < Q := Real.exp_pos _
  set E := Real.exp (π * z.im)
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hxE : ‖xn z‖ * E = 1 := by rw [norm_xn, ← Real.exp_add]; simp
  have hxz0 : 0 < ‖xn z‖ := by rw [norm_xn]; exact Real.exp_pos _
  -- plus sector
  have hGa : ‖Ga τ z‖ * S ≤ Ma * Q / c := by
    rw [Ga_eq_cusp_factor τ z hne]
    exact norm_div_mul_le_of_den hc hS hu (by rw [← hQ]; exact hNa τ z hτ hz)
  have hGb : ‖Gb τ z‖ * S ≤ Mb * Q / c := by
    rw [Gb_eq_cusp_factor τ z hne]
    exact norm_div_mul_le_of_den hc hS hu (by rw [← hQ]; exact hNb τ z hτ hz)
  have hA : ‖APlusKer τ z‖ = π / 3 * ‖Ga τ z‖ := by
    unfold APlusKer
    rw [norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
  have hB : ‖BPlusKer τ z‖ = π / 18 * ‖Gb τ z‖ := by
    unfold BPlusKer
    rw [norm_mul, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
  -- minus sector
  obtain ⟨tP, tX, tPB, tXB⟩ := ht τ hτ
  obtain ⟨wG, wY, w1⟩ := hw z hz
  have hDt := hDb τ hτ
  rw [hQ] at tP tX tPB tXB hDt
  have hNA : ‖mGam z * mP (psi2A τ) (psi4A τ) τ + mb1 z / ModularForm.discriminant z *
      mX 1 (psi2A τ) (psi4A τ) τ + 2 * 1728 * 1 * ModularForm.discriminant τ * mY z‖ ≤
        KA * Q * E := by
    have h0 : ‖mGam z * mP (psi2A τ) (psi4A τ) τ + mb1 z / ModularForm.discriminant z *
        mX 1 (psi2A τ) (psi4A τ) τ + 2 * 1728 * 1 * ModularForm.discriminant τ * mY z‖ *
          ‖xn z‖ ≤ KA * Q := by
      refine (mul_le_mul_of_nonneg_right norm_add₃_le hxz0.le).trans ?_
      simp only [norm_mul, show ‖(2 * 1728 * 1 : ℂ)‖ = 3456 by norm_num]
      have a1 := mul_le_mul wG tP (norm_nonneg _) hMw
      have a2 := mul_le_mul w1 tX (norm_nonneg _) hMw
      have a3 := mul_le_mul hDt wY (by positivity) (by positivity)
      have e : KA * Q = Mw * (Mt * Q) + Mw * (Mt * Q) + 3456 * (D * Q * Mw) := by ring
      linarith
    have h1 := mul_le_mul_of_nonneg_right h0 (by positivity : (0 : ℝ) ≤ E)
    rwa [mul_assoc, hxE, mul_one] at h1
  have hNB : ‖mGam z * mP (psi2B τ) (psi4B τ) τ + mb1 z / ModularForm.discriminant z *
      mX 0 (psi2B τ) (psi4B τ) τ + 2 * 1728 * 0 * ModularForm.discriminant τ * mY z‖ ≤
        KB * Q * E := by
    have h0 : ‖mGam z * mP (psi2B τ) (psi4B τ) τ + mb1 z / ModularForm.discriminant z *
        mX 0 (psi2B τ) (psi4B τ) τ + 2 * 1728 * 0 * ModularForm.discriminant τ * mY z‖ *
          ‖xn z‖ ≤ KB * Q := by
      simp only [mul_zero, zero_mul, add_zero]
      refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) hxz0.le).trans ?_
      simp only [norm_mul]
      have a1 := mul_le_mul wG tPB (norm_nonneg _) hMw
      have a2 := mul_le_mul w1 tXB (norm_nonneg _) hMw
      have e : KB * Q = Mw * (Mt * Q) + Mw * (Mt * Q) := by ring
      linarith
    have h1 := mul_le_mul_of_nonneg_right h0 (by positivity : (0 : ℝ) ≤ E)
    rwa [mul_assoc, hxE, mul_one] at h1
  have hAm : ‖AMinusKer τ z‖ * S ≤ k * (KA * Q * E / c) := by
    change ‖minusForm 1 (psi2A τ) (psi4A τ) (mb0 z) (mb1 z) (mb2 z) τ z‖ * S ≤ _
    rw [minusForm_eq_cusp _ _ _ hne, norm_mul, hk, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_div_mul_le_of_den hc hS hu hNA) (by positivity)
  have hBm : ‖BMinusKer τ z‖ * S ≤ k * (KB * Q * E / c) := by
    change ‖minusForm 0 (psi2B τ) (psi4B τ) (mb0 z) (mb1 z) (mb2 z) τ z‖ * S ≤ _
    rw [minusForm_eq_cusp _ _ _ hne, norm_mul, hk, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_div_mul_le_of_den hc hS hu hNB) (by positivity)
  have hQEQ : Q ≤ Q * E := le_mul_of_one_le_right hQ0.le hE1
  have fin : ∀ a : ℝ, a ≤ C0 → a * Q ≤ C0 * Q * E := fun a ha => by
    calc a * Q ≤ C0 * Q := mul_le_mul_of_nonneg_right ha hQ0.le
      _ ≤ C0 * (Q * E) := mul_le_mul_of_nonneg_left hQEQ hC0.le
      _ = C0 * Q * E := by ring
  have fin2 : ∀ a : ℝ, a ≤ C0 → a * (Q * E) ≤ C0 * Q * E := fun a ha => by
    calc a * (Q * E) ≤ C0 * (Q * E) :=
          mul_le_mul_of_nonneg_right ha (mul_nonneg hQ0.le (by linarith))
      _ = C0 * Q * E := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hA, mul_assoc]
    calc π / 3 * (‖Ga τ z‖ * S) ≤ π / 3 * (Ma * Q / c) :=
          mul_le_mul_of_nonneg_left hGa (by positivity)
      _ = π / 3 * (Ma / c) * Q := by ring
      _ ≤ _ := fin _ (by linarith)
  · rw [hB, mul_assoc]
    calc π / 18 * (‖Gb τ z‖ * S) ≤ π / 18 * (Mb * Q / c) :=
          mul_le_mul_of_nonneg_left hGb (by positivity)
      _ = π / 18 * (Mb / c) * Q := by ring
      _ ≤ _ := fin _ (by linarith)
  · refine hAm.trans ?_
    calc k * (KA * Q * E / c) = k * (KA / c) * (Q * E) := by ring
      _ ≤ _ := fin2 _ (by linarith)
  · refine hBm.trans ?_
    calc k * (KB * Q * E / c) = k * (KB / c) * (Q * E) := by ring
      _ ≤ _ := fin2 _ (by linarith)

/-- **Minus sector at the cusp, to order `q²`:** for fixed `z` with `Im z ≥ 1/2`, `A₋(τ, z)` and
`B₋(τ, z)` are `O(e^{-4π Im τ})` as `Im τ → ∞`, uniformly in `Re τ`. -/
theorem exists_minus_AB_tau_decay {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ∃ Y C : ℝ, 1 / 2 ≤ Y ∧ 0 < C ∧ ∀ τ : ℍ, Y ≤ τ.im →
      ‖AMinusKer τ z‖ ≤ C * Real.exp (-4 * π * τ.im) ∧
      ‖BMinusKer τ z‖ ≤ C * Real.exp (-4 * π * τ.im) := by
  obtain ⟨C, hC, hK⟩ := exists_kernel_AB_q_bound_of_jInv_bound (c := 1 / 8) (by norm_num)
  obtain ⟨Yj, hYj, hj⟩ := exists_jInv_sub_lower' z
  set E := Real.exp (π * z.im)
  refine ⟨max Yj z.im, C * E, le_max_of_le_left hYj, by positivity, fun τ hτ => ?_⟩
  have hτj : Yj ≤ τ.im := le_of_max_le_left hτ
  have hτz : z.im ≤ τ.im := le_of_max_le_right hτ
  have hτ2 : 1 / 2 ≤ τ.im := hYj.trans hτj
  set a := Real.exp (2 * π * τ.im)
  set b := Real.exp (2 * π * z.im)
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 ≤ b := (Real.exp_pos _).le
  have hba : b ≤ a := Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have hu : 1 / 8 * (a + b) ≤ ‖jInv τ - jInv z‖ := by linarith [hj τ hτj]
  obtain ⟨h1, h2, h3, h4⟩ := hK τ z hτ2 hz hu
  have hQ : Real.exp (-2 * π * τ.im) = Real.exp (-4 * π * τ.im) * a := by
    rw [← Real.exp_add]; congr 1; ring
  have key : ∀ v : ℝ, 0 ≤ v → v * (a + b) ≤ C * Real.exp (-2 * π * τ.im) * E →
      v ≤ C * E * Real.exp (-4 * π * τ.im) := fun v hv h => by
    rw [hQ] at h
    have h' : v * a ≤ (C * E * Real.exp (-4 * π * τ.im)) * a := by nlinarith
    exact le_of_mul_le_mul_right h' ha
  exact ⟨key _ (norm_nonneg _) h3, key _ (norm_nonneg _) h4⟩

/-- `‖j(τ) - j(z)‖ ≥ (e^{2π Im τ} + e^{2π Im z}) / 8` for `Im τ` large and `Im z ≥ 1/2`, when the
two points are separated: their heights differ by at least `1`, or their real parts differ by
a quarter-period or more (`cos (2π (Re τ - Re z)) ≤ 0`). -/
theorem exists_jInv_sub_lower_sep :
    ∃ Y₀ : ℝ, 1 / 2 ≤ Y₀ ∧ ∀ τ z : ℍ, Y₀ ≤ τ.im → 1 / 2 ≤ z.im →
      (z.im + 1 ≤ τ.im ∨ τ.im + 1 ≤ z.im ∨ Real.cos (2 * π * (τ.re - z.re)) ≤ 0) →
      1 / 8 * (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im)) ≤ ‖jInv τ - jInv z‖ := by
  obtain ⟨Y, hY⟩ := eventually_atTop.mp
    ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop Real.pi_pos)).eventually
      (eventually_ge_atTop ((2 : ℝ) ^ 80)))
  refine ⟨max Y (1 / 2), le_max_right _ _, fun τ z hτ hz hsep => ?_⟩
  have hτ2 : 1 / 2 ≤ τ.im := le_trans (le_max_right _ _) hτ
  have hα : (2 : ℝ) ^ 80 ≤ Real.exp (π * τ.im) := hY τ.im (le_of_max_le_left hτ)
  set α := Real.exp (π * τ.im)
  set β := Real.exp (π * z.im)
  have hα0 : 0 < α := Real.exp_pos _
  have hβ0 : 0 < β := Real.exp_pos _
  have hsq : ∀ y : ℝ, Real.exp (2 * π * y) = Real.exp (π * y) ^ 2 := fun y => by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hsq τ.im, hsq z.im]
  set A := cexp (-2 * π * I * (τ : ℂ))
  set B := cexp (-2 * π * I * (z : ℂ))
  have hnA : ‖A‖ = α ^ 2 := by
    rw [← hsq, Complex.norm_exp]; congr 1
    have : (-2 * π * I * (τ : ℂ)) = ((-2 * π : ℝ) : ℂ) * (I * (τ : ℂ)) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]; ring
  have hnB : ‖B‖ = β ^ 2 := by
    rw [← hsq, Complex.norm_exp]; congr 1
    have : (-2 * π * I * (z : ℂ)) = ((-2 * π : ℝ) : ℂ) * (I * (z : ℂ)) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]; ring
  -- the main term: `‖A - B‖ ≥ max(‖A‖, ‖B‖) / 2`
  have hmain : α ^ 2 ≤ 2 * ‖A - B‖ ∧ β ^ 2 ≤ 2 * ‖A - B‖ := by
    rcases hsep with h | h | hcos
    · have hle : β ≤ Real.exp (-π) * α := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
      have hsmall : Real.exp (-π) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith [Real.add_one_le_exp π, Real.two_le_pi]
      have hβα : β ≤ α / 2 := by nlinarith
      have htri := norm_sub_norm_le A B
      rw [hnA, hnB] at htri
      constructor <;> nlinarith
    · have hle : α ≤ Real.exp (-π) * β := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
      have hsmall : Real.exp (-π) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith [Real.add_one_le_exp π, Real.two_le_pi]
      have hαβ : α ≤ β / 2 := by nlinarith
      have htri := norm_sub_norm_le B A
      rw [hnA, hnB, norm_sub_rev] at htri
      constructor <;> nlinarith
    · -- `Re (B / A) ≤ 0` and `Re (A / B) ≤ 0`
      have hA0 : A ≠ 0 := Complex.exp_ne_zero _
      have hB0 : B ≠ 0 := Complex.exp_ne_zero _
      have hre : ∀ u v : ℂ, Real.cos (u - v).im ≤ 0 →
          (cexp u / cexp v).re ≤ 0 := fun u v h => by
        rw [← Complex.exp_sub, Complex.exp_re]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h
      have him1 : (-2 * π * I * (z : ℂ) - -2 * π * I * (τ : ℂ)).im =
          2 * π * (τ.re - z.re) := by
        simp [Complex.mul_im]; ring
      have him2 : (-2 * π * I * (τ : ℂ) - -2 * π * I * (z : ℂ)).im =
          -(2 * π * (τ.re - z.re)) := by
        simp [Complex.mul_im]; ring
      have r1 : (B / A).re ≤ 0 := hre _ _ (by rw [him1]; exact hcos)
      have r2 : (A / B).re ≤ 0 := hre _ _ (by rw [him2, Real.cos_neg]; exact hcos)
      have e1 : ‖A - B‖ = ‖A‖ * ‖1 - B / A‖ := by
        rw [← norm_mul, mul_sub, mul_one, mul_div_cancel₀ _ hA0]
      have e2 : ‖A - B‖ = ‖B‖ * ‖A / B - 1‖ := by
        rw [← norm_mul, mul_sub, mul_one, mul_div_cancel₀ _ hB0]
      have g1 : 1 ≤ ‖1 - B / A‖ := by
        have := Complex.re_le_norm (1 - B / A)
        rw [Complex.sub_re, Complex.one_re] at this; linarith
      have g2 : 1 ≤ ‖A / B - 1‖ := by
        have := Complex.re_le_norm (-(A / B - 1))
        rw [norm_neg, Complex.neg_re, Complex.sub_re, Complex.one_re] at this; linarith
      rw [hnA] at e1; rw [hnB] at e2
      constructor <;> nlinarith [sq_nonneg α, sq_nonneg β, norm_nonneg (A - B)]
  -- the error terms
  have herrτ := CKMRVDimEightKernels.norm_jInv_sub_exp_le_of_half_le hτ2
  have herrz := CKMRVDimEightKernels.norm_jInv_sub_exp_le_of_half_le hz
  change ‖jInv τ - A‖ ≤ (2 : ℝ) ^ 75 * α at herrτ
  change ‖jInv z - B‖ ≤ (2 : ℝ) ^ 75 * β at herrz
  have htri : ‖A - B‖ ≤ ‖jInv τ - jInv z‖ + (2 : ℝ) ^ 75 * α + (2 : ℝ) ^ 75 * β := by
    have : A - B = (jInv τ - jInv z) - (jInv τ - A) + (jInv z - B) := by ring
    rw [this]
    have h1 := norm_add_le (jInv τ - jInv z - (jInv τ - A)) (jInv z - B)
    have h2 := norm_sub_le (jInv τ - jInv z) (jInv τ - A)
    linarith
  obtain ⟨hmA, hmB⟩ := hmain
  rcases le_total β α with h | h
  · nlinarith
  · nlinarith

/-! #### The contour bounds with the `e^{-2π Im τ}` factor (height-1 line and high ray) -/

/-- Off-diagonal uniform form of `exists_kernel_AB_q_bound_of_jInv_bound` for separated points. -/
theorem exists_kernel_AB_q_bound_sep :
    ∃ Y C : ℝ, 3 ≤ Y ∧ 0 < C ∧ ∀ τ z : ℍ, Y ≤ τ.im → 1 / 2 ≤ z.im →
      (z.im + 1 ≤ τ.im ∨ τ.im + 1 ≤ z.im ∨ Real.cos (2 * π * (τ.re - z.re)) ≤ 0) →
      ‖APlusKer τ z‖ ≤ C * Real.exp (-2 * π * τ.im) * Real.exp (-π * z.im) ∧
      ‖BPlusKer τ z‖ ≤ C * Real.exp (-2 * π * τ.im) * Real.exp (-π * z.im) ∧
      ‖AMinusKer τ z‖ ≤ C * Real.exp (-2 * π * τ.im) * Real.exp (-π * z.im) ∧
      ‖BMinusKer τ z‖ ≤ C * Real.exp (-2 * π * τ.im) * Real.exp (-π * z.im) := by
  obtain ⟨Y₀, hY₀, hsep⟩ := exists_jInv_sub_lower_sep
  obtain ⟨C, hC, hK⟩ := exists_kernel_AB_q_bound_of_jInv_bound (c := 1 / 8) (by norm_num)
  refine ⟨max Y₀ 3, C, le_max_right _ _, hC, fun τ z hτ hz hs => ?_⟩
  have hτ2 : 1 / 2 ≤ τ.im := by linarith [le_max_left Y₀ 3, le_max_right Y₀ 3]
  obtain ⟨h1, h2, h3, h4⟩ := hK τ z hτ2 hz (hsep τ z (le_of_max_le_left hτ) hz hs)
  set a := Real.exp (2 * π * τ.im)
  set b := Real.exp (2 * π * z.im)
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have hbE : Real.exp (π * z.im) = Real.exp (-π * z.im) * b := by
    rw [← Real.exp_add]; congr 1; ring
  have key : ∀ v : ℝ, 0 ≤ v → v * (a + b) ≤ C * Real.exp (-2 * π * τ.im) * Real.exp (π * z.im) →
      v ≤ C * Real.exp (-2 * π * τ.im) * Real.exp (-π * z.im) := fun v hv h => by
    rw [hbE] at h
    have h' : v * b ≤ (C * Real.exp (-2 * π * τ.im) * Real.exp (-π * z.im)) * b := by
      nlinarith
    exact le_of_mul_le_mul_right h' hb
  exact ⟨key _ (norm_nonneg _) h1, key _ (norm_nonneg _) h2, key _ (norm_nonneg _) h3,
    key _ (norm_nonneg _) h4⟩

private lemma im_S_smul_line {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    1 / 2 ≤ (ModularGroup.S • ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I)).im ∧
      (ModularGroup.S • ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I)).im ≤ 1 := by
  set w := ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I)
  have hpos : 0 < ((x : ℂ) + ((1 : ℝ) : ℂ) * I).im := by simp
  have hw : (w : ℂ) = (x : ℂ) + ((1 : ℝ) : ℂ) * I := by
    simp only [w]; rw [UpperHalfPlane.ofComplex_apply_of_im_pos hpos]
  have hwr : w.re = x := by change (w : ℂ).re = x; rw [hw]; simp
  have hwi : w.im = 1 := by change (w : ℂ).im = 1; rw [hw]; simp
  have hSim : (ModularGroup.S • w).im = w.im / (w.re ^ 2 + w.im ^ 2) := by
    rw [UpperHalfPlane.modular_S_smul]
    change ((-(w : ℂ))⁻¹).im = _
    rw [Complex.inv_im, Complex.neg_im, neg_neg, Complex.normSq_neg, Complex.normSq_apply]
    simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, sq]
  rw [hSim, hwr, hwi]
  have hx : x ^ 2 ≤ 1 := by nlinarith
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg x]

/-- **Height-1 line bound with the `τ`-decay factor**, for the four `A`/`B` kernels: on the image
`S • (x + i)`, `x ∈ [-1, 1]`, of the height-1 line, `‖K(τ, ·)‖ ≤ C e^{-2π Im τ}` for `Im τ ≥ Y`. -/
theorem exists_bound_on_line_one_AB_decay :
    ∃ Y C : ℝ, 11 / 10 ≤ Y ∧ 0 < C ∧ ∀ τ : ℍ, Y ≤ τ.im → ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
      let z := ModularGroup.S • ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I)
      ‖APlusKer τ z‖ ≤ C * Real.exp (-2 * π * τ.im) ∧
      ‖BPlusKer τ z‖ ≤ C * Real.exp (-2 * π * τ.im) ∧
      ‖AMinusKer τ z‖ ≤ C * Real.exp (-2 * π * τ.im) ∧
      ‖BMinusKer τ z‖ ≤ C * Real.exp (-2 * π * τ.im) := by
  obtain ⟨Y, C, hY, hC, hK⟩ := exists_kernel_AB_q_bound_sep
  refine ⟨Y, C, by linarith, hC, fun τ hτ x hx1 hx2 => ?_⟩
  intro z
  obtain ⟨hz1, hz2⟩ := im_S_smul_line hx1 hx2
  obtain ⟨h1, h2, h3, h4⟩ := hK τ z hτ hz1 (Or.inl (by linarith))
  have he : Real.exp (-π * z.im) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hc : 0 ≤ C * Real.exp (-2 * π * τ.im) := by positivity
  have fin : ∀ v : ℝ, v ≤ C * Real.exp (-2 * π * τ.im) * Real.exp (-π * z.im) →
      v ≤ C * Real.exp (-2 * π * τ.im) := fun v h =>
    h.trans (mul_le_of_le_one_right hc he)
  exact ⟨fin _ h1, fin _ h2, fin _ h3, fin _ h4⟩

/-- For `Im τ ≥ 3`, the only `SL(2, ℤ)`-orbit point of `τ` with `Im ≥ 1` and real part within
distance `< 1` of `Re τ` is `τ` itself. -/
private lemma orbit_band_eq {τ w : ℍ} (hτ : 3 ≤ τ.im) (hw : 1 ≤ w.im) (hre : |w.re - τ.re| < 1)
    {γ : SL(2, ℤ)} (heq : w = γ • τ) : w = τ := by
  by_cases hc : γ 1 0 = 0
  · obtain ⟨n, hn⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero hc
    rw [hn, UpperHalfPlane.modular_T_zpow_smul] at heq
    have hwre : w.re = (n : ℝ) + τ.re := by rw [heq]; simp
    have hn0 : n = 0 := by
      have habs : |(n : ℝ)| < 1 := by rw [show (n : ℝ) = w.re - τ.re by linarith]; exact hre
      rw [← Int.cast_abs] at habs
      have : |n| < 1 := by exact_mod_cast habs
      have := abs_lt.mp this
      omega
    rw [heq, hn0]; simp
  · exfalso
    have him := ModularGroup.im_smul_eq_div_normSq γ τ
    have hcs := τ.c_mul_im_sq_le_normSq_denom γ
    have hc1 : (1 : ℝ) ≤ ((γ 1 0 : ℤ) : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ (γ 1 0) ^ 2 := by
        have := Int.one_le_abs hc; nlinarith [sq_abs (γ 1 0)]
      exact_mod_cast this
    have hcs' : τ.im ^ 2 ≤ Complex.normSq (UpperHalfPlane.denom γ τ) := by
      have e : ((γ : GL (Fin 2) ℝ) 1 0) = ((γ 1 0 : ℤ) : ℝ) := by simp
      rw [e, mul_pow] at hcs
      nlinarith [sq_nonneg τ.im]
    have hpos : 0 < τ.im ^ 2 := by positivity
    have hwim : w.im ≤ 1 / τ.im := by
      rw [heq, him, div_le_div_iff₀ (lt_of_lt_of_le hpos hcs') τ.im_pos]
      nlinarith
    have : 1 / τ.im ≤ 1 / 3 := by
      rw [div_le_div_iff₀ τ.im_pos (by norm_num)]; linarith
    linarith

/-- Max modulus on the band rectangle `[Re τ - 1/2, Re τ + 1/2] × [Im τ - 1, Im τ + 1]` around
`τ`, for a function holomorphic off the orbit of `τ` with a removable singularity at `τ`. -/
private lemma mmp_band_apply {τ : ℍ} {C t : ℝ} (hτ : 3 ≤ τ.im) (hre : |τ.re| ≤ 1 / 2)
    (ht : 0 < t) (htl : τ.im - 1 ≤ t) (htu : t ≤ τ.im + 1) (hne : imPt t ht ≠ τ)
    {F : ℍ → ℂ}
    (hdiff : ∀ z : ℍ, (∀ γ : SL(2, ℤ), z ≠ γ • τ) →
      DifferentiableAt ℂ (fun w => F (ofComplex w)) (z : ℂ))
    (hlim : ∃ L : ℂ, Tendsto (fun w => F (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L))
    (hedge : ∀ z : ℍ,
      ((z.re = τ.re - 1 / 2 ∨ z.re = τ.re + 1 / 2) ∧ τ.im - 1 ≤ z.im ∧ z.im ≤ τ.im + 1) ∨
       (z.im = τ.im - 1 ∨ z.im = τ.im + 1) →
      ‖F z‖ ≤ C * Real.exp (-π * z.im)) :
    ‖F (imPt t ht)‖ ≤ C * Real.exp (-π * t) := by
  set a := τ.re - 1 / 2
  set b := τ.re + 1 / 2
  set y₁ := τ.im - 1
  set y₂ := τ.im + 1
  have ha' : a = τ.re - 1 / 2 := rfl
  have hb' : b = τ.re + 1 / 2 := rfl
  have hy₁' : y₁ = τ.im - 1 := rfl
  have hy₂' : y₂ = τ.im + 1 := rfl
  have hab : a < b := by linarith
  have hy : y₁ < y₂ := by linarith
  let V : Set ℂ := Set.Ioo (a - 1 / 10) (b + 1 / 10) ×ℂ Set.Ioo (y₁ - 1 / 10) (y₂ + 1 / 10)
  have hV_open : IsOpen V := isOpen_Ioo.reProdIm isOpen_Ioo
  have hV_sub : (Set.Icc a b ×ℂ Set.Icc y₁ y₂) ⊆ V := by
    rintro w ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let s : Finset ℂ := {(τ : ℂ)}
  have hs_in : ∀ c ∈ s, c ∈ Set.Ioo a b ×ℂ Set.Ioo y₁ y₂ := by
    intro c hc
    rw [Finset.mem_singleton.mp hc]
    exact ⟨⟨by simp only [UpperHalfPlane.coe_re]; linarith,
        by simp only [UpperHalfPlane.coe_re]; linarith⟩,
      ⟨by simp only [UpperHalfPlane.coe_im]; linarith,
        by simp only [UpperHalfPlane.coe_im]; linarith⟩⟩
  let f : ℂ → ℂ := fun w => cexp (-π * I * w) * F (ofComplex w)
  have hf_diff : DifferentiableOn ℂ f (V \ (s : Set ℂ)) := by
    intro w ⟨hwV, hws⟩
    have hwpos : 0 < w.im := by linarith [hwV.2.1]
    let z : ℍ := ⟨w, hwpos⟩
    have hdisj : ∀ γ : SL(2, ℤ), z ≠ γ • τ := fun γ heq => by
      have hzre : |z.re - τ.re| < 1 := abs_lt.mpr
        ⟨by change -1 < w.re - τ.re; linarith [hwV.1.1],
          by change w.re - τ.re < 1; linarith [hwV.1.2]⟩
      have hzim : 1 ≤ z.im := by change 1 ≤ w.im; linarith [hwV.2.1]
      have hz_eq := orbit_band_eq hτ hzim hzre heq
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
  have hbd : ∀ w ∈ frontier (Set.Ioo a b ×ℂ Set.Ioo y₁ y₂), ‖f w‖ ≤ C := by
    intro w hw
    have hw_cases := mem_frontier_reProdIm_Ioo hab hy hw
    have hwpos : 0 < w.im := by
      rcases hw_cases with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> linarith
    let z : ℍ := ⟨w, hwpos⟩
    have hof : ofComplex w = z := UpperHalfPlane.ofComplex_apply_of_im_pos hwpos
    have hzre_eq : z.re = w.re := rfl
    have hzim_eq : z.im = w.im := rfl
    have hz_case : ((z.re = τ.re - 1 / 2 ∨ z.re = τ.re + 1 / 2) ∧ τ.im - 1 ≤ z.im ∧
        z.im ≤ τ.im + 1) ∨ (z.im = τ.im - 1 ∨ z.im = τ.im + 1) := by
      rcases hw_cases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩
      · exact Or.inl ⟨Or.inl (hzre_eq.trans h1), hzim_eq ▸ h2, hzim_eq ▸ h3⟩
      · exact Or.inl ⟨Or.inr (hzre_eq.trans h1), hzim_eq ▸ h2, hzim_eq ▸ h3⟩
      · exact Or.inr (Or.inl (hzim_eq.trans h3))
      · exact Or.inr (Or.inr (hzim_eq.trans h3))
    have hFz := hedge z hz_case
    rw [hzim_eq] at hFz
    simp only [f, hof, norm_mul, norm_cexp_neg_pi_I_mul]
    have hprod : Real.exp (π * w.im) * Real.exp (-π * w.im) = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.exp (π * w.im) * ‖F z‖
        ≤ Real.exp (π * w.im) * (C * Real.exp (-π * w.im)) := by gcongr
      _ = C * (Real.exp (π * w.im) * Real.exp (-π * w.im)) := by ring
      _ = C := by rw [hprod, mul_one]
  have hz_mem : ((imPt t ht : ℍ) : ℂ) ∈ Set.Icc a b ×ℂ Set.Icc y₁ y₂ := by
    have := abs_le.mp hre
    exact ⟨⟨by simp only [UpperHalfPlane.coe_re, imPt_re]; linarith,
      by simp only [UpperHalfPlane.coe_re, imPt_re]; linarith⟩,
      ⟨by simp only [UpperHalfPlane.coe_im, imPt_im]; linarith,
      by simp only [UpperHalfPlane.coe_im, imPt_im]; linarith⟩⟩
  have hz_not : ((imPt t ht : ℍ) : ℂ) ∉ s := fun h =>
    hne (UpperHalfPlane.ext (Finset.mem_singleton.mp h))
  have hmmp := norm_le_of_mmp_rect_removable hab hy hV_open hV_sub hs_in
    hf_diff hf_lim hbd hz_mem hz_not
  simp only [f, UpperHalfPlane.ofComplex_apply, norm_mul, norm_cexp_neg_pi_I_mul,
    UpperHalfPlane.coe_im, imPt_im] at hmmp
  have hprod : Real.exp (-π * t) * Real.exp (π * t) = 1 := by rw [← Real.exp_add]; simp
  calc ‖F (imPt t ht)‖
      = Real.exp (-π * t) * (Real.exp (π * t) * ‖F (imPt t ht)‖) := by
        rw [← mul_assoc, hprod, one_mul]
    _ ≤ Real.exp (-π * t) * C := by gcongr
    _ = C * Real.exp (-π * t) := by ring

private lemma kernels_tau_vadd_int (n : ℤ) (τ z : ℍ) :
    APlusKer ((n : ℝ) +ᵥ τ) z = APlusKer τ z ∧ BPlusKer ((n : ℝ) +ᵥ τ) z = BPlusKer τ z ∧
      AMinusKer ((n : ℝ) +ᵥ τ) z = AMinusKer τ z ∧
        BMinusKer ((n : ℝ) +ᵥ τ) z = BMinusKer τ z :=
  ⟨vadd_int_of_periodic (fun u => APlusKer u z) (fun u => APlusKer_tau_vadd_one u z) n τ,
    vadd_int_of_periodic (fun u => BPlusKer u z) (fun u => BPlusKer_tau_vadd_one u z) n τ,
    vadd_int_of_periodic (fun u => AMinusKer u z) (fun u => AMinusKer_tau_vadd_one u z) n τ,
    vadd_int_of_periodic (fun u => BMinusKer u z) (fun u => BMinusKer_tau_vadd_one u z) n τ⟩

/-- **High-ray bound with the `τ`-decay factor**, for the four `A`/`B` kernels: on the ray
`z = i t`, `t > 1`, off the orbit of `τ`, `‖K(τ, i t)‖ ≤ C e^{-2π Im τ} e^{-π t}` for
`Im τ ≥ Y`, any `Re τ`. -/
theorem exists_bound_hi_on_ray_AB_decay :
    ∃ Y C : ℝ, 11 / 10 ≤ Y ∧ 0 < C ∧ ∀ τ : ℍ, Y ≤ τ.im →
      ∀ (t : ℝ) (ht : 0 < t), 1 < t → (∀ γ : SL(2, ℤ), imPt t ht ≠ γ • τ) →
        ‖APlusKer τ (imPt t ht)‖ ≤ C * Real.exp (-2 * π * τ.im) * Real.exp (-π * t) ∧
        ‖BPlusKer τ (imPt t ht)‖ ≤ C * Real.exp (-2 * π * τ.im) * Real.exp (-π * t) ∧
        ‖AMinusKer τ (imPt t ht)‖ ≤ C * Real.exp (-2 * π * τ.im) * Real.exp (-π * t) ∧
        ‖BMinusKer τ (imPt t ht)‖ ≤ C * Real.exp (-2 * π * τ.im) * Real.exp (-π * t) := by
  obtain ⟨Y, C, hY, hC, hK⟩ := exists_kernel_AB_q_bound_sep
  refine ⟨Y, C, by linarith, hC, fun τ hτ t ht ht1 horb => ?_⟩
  have hz : 1 / 2 ≤ (imPt t ht).im := by rw [imPt_im]; linarith
  by_cases hfar : t + 1 ≤ τ.im ∨ τ.im + 1 ≤ t
  · have h := hK τ (imPt t ht) hτ hz (by
      rcases hfar with h | h
      · exact Or.inl (by rw [imPt_im]; exact h)
      · exact Or.inr (Or.inl (by rw [imPt_im]; exact h)))
    simpa only [imPt_im] using h
  push Not at hfar
  obtain ⟨hf1, hf2⟩ := hfar
  -- reduce `τ` to the strip `|Re τ| ≤ 1/2`
  set n := round τ.re
  set τ' : ℍ := ((-n : ℤ) : ℝ) +ᵥ τ
  have hτ'im : τ'.im = τ.im := by simp [τ']
  have hτ're : |τ'.re| ≤ 1 / 2 := by
    have h := abs_sub_round τ.re
    simp only [τ', UpperHalfPlane.vadd_re, Int.cast_neg]
    rwa [neg_add_eq_sub]
  have hτ_eq : τ = (n : ℝ) +ᵥ τ' := by simp only [τ']; rw [vadd_vadd]; simp
  have horb' : ∀ γ : SL(2, ℤ), imPt t ht ≠ γ • τ' := fun γ => by
    simp only [τ']
    rw [← UpperHalfPlane.modular_T_zpow_smul, ← mul_smul]; exact horb _
  have hτ'3 : 3 ≤ τ'.im := by rw [hτ'im]; linarith
  have hne : imPt t ht ≠ τ' := by simpa using horb' 1
  have h4 : E₄ τ' ≠ 0 := E₄_ne_zero_of_im_gt_one (by linarith)
  have h6 : E₆ τ' ≠ 0 := E₆_ne_zero_of_im_gt_one (by linarith)
  have hτ'Y : Y ≤ τ'.im := by rw [hτ'im]; exact hτ
  -- edge bounds on the band rectangle around `τ'`
  have hedge : ∀ z : ℍ,
      ((z.re = τ'.re - 1 / 2 ∨ z.re = τ'.re + 1 / 2) ∧ τ'.im - 1 ≤ z.im ∧ z.im ≤ τ'.im + 1) ∨
       (z.im = τ'.im - 1 ∨ z.im = τ'.im + 1) →
      ‖APlusKer τ' z‖ ≤ C * Real.exp (-2 * π * τ'.im) * Real.exp (-π * z.im) ∧
      ‖BPlusKer τ' z‖ ≤ C * Real.exp (-2 * π * τ'.im) * Real.exp (-π * z.im) ∧
      ‖AMinusKer τ' z‖ ≤ C * Real.exp (-2 * π * τ'.im) * Real.exp (-π * z.im) ∧
      ‖BMinusKer τ' z‖ ≤ C * Real.exp (-2 * π * τ'.im) * Real.exp (-π * z.im) := by
    intro z hzc
    rcases hzc with ⟨hre, hlo, -⟩ | him
    · refine hK τ' z hτ'Y (by linarith) (Or.inr (Or.inr ?_))
      rcases hre with h | h
      · rw [h, show 2 * π * (τ'.re - (τ'.re - 1 / 2)) = π by ring, Real.cos_pi]; norm_num
      · rw [h, show 2 * π * (τ'.re - (τ'.re + 1 / 2)) = -π by ring, Real.cos_neg,
          Real.cos_pi]; norm_num
    · rcases him with h | h
      · exact hK τ' z hτ'Y (by linarith) (Or.inl (by linarith))
      · exact hK τ' z hτ'Y (by linarith) (Or.inr (Or.inl (by linarith)))
  have hmm : ∀ {F : ℍ → ℂ}, (∀ z : ℍ, (∀ γ : SL(2, ℤ), z ≠ γ • τ') →
      DifferentiableAt ℂ (fun w => F (ofComplex w)) (z : ℂ)) →
      (∃ L : ℂ, Tendsto (fun w => F (ofComplex w)) (𝓝[≠] (τ' : ℂ)) (𝓝 L)) →
      (∀ z : ℍ,
        ((z.re = τ'.re - 1 / 2 ∨ z.re = τ'.re + 1 / 2) ∧ τ'.im - 1 ≤ z.im ∧ z.im ≤ τ'.im + 1) ∨
         (z.im = τ'.im - 1 ∨ z.im = τ'.im + 1) →
        ‖F z‖ ≤ C * Real.exp (-2 * π * τ'.im) * Real.exp (-π * z.im)) →
      ‖F (imPt t ht)‖ ≤ C * Real.exp (-2 * π * τ.im) * Real.exp (-π * t) := fun hd hl he => by
    have := mmp_band_apply hτ'3 hτ're ht (by rw [hτ'im]; linarith) (by rw [hτ'im]; linarith)
      hne hd hl he
    rwa [hτ'im] at this
  obtain ⟨e1, e2, e3, e4⟩ := kernels_tau_vadd_int n τ' (imPt t ht)
  have f1 : APlusKer τ (imPt t ht) = APlusKer τ' (imPt t ht) := by
    conv_lhs => rw [hτ_eq]
    exact e1
  have f2 : BPlusKer τ (imPt t ht) = BPlusKer τ' (imPt t ht) := by
    conv_lhs => rw [hτ_eq]
    exact e2
  have f3 : AMinusKer τ (imPt t ht) = AMinusKer τ' (imPt t ht) := by
    conv_lhs => rw [hτ_eq]
    exact e3
  have f4 : BMinusKer τ (imPt t ht) = BMinusKer τ' (imPt t ht) := by
    conv_lhs => rw [hτ_eq]
    exact e4
  rw [f1, f2, f3, f4]
  exact ⟨hmm (fun z hd => (differentiableAt_kernels_z_of_orbit_disjoint hd).1)
      (exists_tendsto_APlusKer_at_self h4 h6) (fun z hz => (hedge z hz).1),
    hmm (fun z hd => (differentiableAt_kernels_z_of_orbit_disjoint hd).2.1)
      (exists_tendsto_BPlusKer_at_self h4 h6) (fun z hz => (hedge z hz).2.1),
    hmm (fun z hd => (differentiableAt_kernels_z_of_orbit_disjoint hd).2.2.2.1)
      (exists_tendsto_AMinusKer_at_self h4 h6) (fun z hz => (hedge z hz).2.2.1),
    hmm (fun z hd => (differentiableAt_kernels_z_of_orbit_disjoint hd).2.2.2.2.1)
      (exists_tendsto_BMinusKer_at_self h4 h6) (fun z hz => (hedge z hz).2.2.2)⟩


/-! #### The strip kernels `K_Z` and `P_S` of the `U₂` component (request R1)

`τ⁻¹² B₊(S•τ, z) = τ² B₊ - (2i/π) τ A₊ + (2i/π) K_Z` and `τ⁻¹² B₋(S•τ, w) = P_S(τ, w)`, where
`P_S` is the `minusForm` with the `L_S`-coefficients of `ψ₂` and `ψ₄`. Both kernels have the single
denominator `j(τ) - j(z)`: `K_Z (j(τ) - j(z)) = E₄E₆(τ) (ω(z) j(τ) - zG₂(z))` is `O(e^{2π Im τ})`,
and `P_S (j(τ) - j(w))` is `O(e^{π Im τ} e^{π Im w})`. -/

/-- The minus-sector `U₂` kernel: the `minusForm` with the `L_S`-coefficients of `ψ₂` and `ψ₄`. -/
def PSKer (τ w : ℍ) : ℂ :=
  minusForm 0 (-(theta3 τ ^ 4 + theta2 τ ^ 4))
    ((theta3 τ ^ 4) ^ 2 + (theta2 τ ^ 4) ^ 2 - 2 * (theta4 τ ^ 4) ^ 2)
    (mb0 w) (mb1 w) (mb2 w) τ w

open GoodKer in
lemma goodKer_KZ : GoodKer KZ :=
  ((((left holH_E₄).mul (left holH_E₆)).mul (right holH_E₄_div_disc)).divJ.add
    (((left holH_E₄).mul (left holH_E₆)).mul (right holH_omega))).congr fun τ z => by
      unfold KZ K10; ring

lemma goodKer_PSKer : GoodKer PSKer :=
  goodKer_minusForm 0 ((holH_theta3.pow 4).add (holH_theta2.pow 4)).neg
    ((((holH_theta3.pow 4).pow 2).add ((holH_theta2.pow 4).pow 2)).sub
      (((holH_theta4.pow 4).pow 2).const_mul 2)) holH_mb0 holH_mb1 holH_mb2

theorem KZ_diff_z {τ z : ℍ} (hdisj : ∀ γ : SL(2, ℤ), z ≠ γ • τ) :
    DifferentiableAt ℂ (fun w => KZ τ (ofComplex w)) (z : ℂ) :=
  (goodKer_KZ.2 τ z (jInv_ne_of_orbit_disjoint hdisj)).1

theorem KZ_diff_tau {τ z : ℍ} (hdisj : ∀ γ : SL(2, ℤ), z ≠ γ • τ) :
    DifferentiableAt ℂ (fun w => KZ (ofComplex w) z) (τ : ℂ) :=
  (goodKer_KZ.2 τ z (jInv_ne_of_orbit_disjoint hdisj)).2

theorem PSKer_diff_z {τ z : ℍ} (hdisj : ∀ γ : SL(2, ℤ), z ≠ γ • τ) :
    DifferentiableAt ℂ (fun w => PSKer τ (ofComplex w)) (z : ℂ) :=
  (goodKer_PSKer.2 τ z (jInv_ne_of_orbit_disjoint hdisj)).1

theorem PSKer_diff_tau {τ z : ℍ} (hdisj : ∀ γ : SL(2, ℤ), z ≠ γ • τ) :
    DifferentiableAt ℂ (fun w => PSKer (ofComplex w) z) (τ : ℂ) :=
  (goodKer_PSKer.2 τ z (jInv_ne_of_orbit_disjoint hdisj)).2

/-- `K_Z (j(τ) - j(z)) = E₄E₆(τ) (ω(z) j(τ) - zG₂(z))`. -/
lemma KZ_mul_jInv_sub (τ z : ℍ) :
    KZ τ z * (jInv τ - jInv z) = E₄ τ * E₆ τ *
      (MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.omega z * jInv τ - zG2 z) ∨
    jInv τ = jInv z := by
  by_cases hne : jInv τ = jInv z
  · exact Or.inr hne
  left
  have hu : jInv τ - jInv z ≠ 0 := sub_ne_zero.mpr hne
  have hz := disc_ne_zero z
  have hK : K10 τ z * (jInv τ - jInv z) = E₄ τ * E₆ τ * (E₄ z / ModularForm.discriminant z) := by
    unfold K10; exact div_mul_cancel₀ _ hu
  unfold KZ
  rw [add_mul, hK]
  unfold MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.omega zG2
  rw [show jInv z = E₄ z ^ 3 / ModularForm.discriminant z from rfl]
  field_simp
  ring

private lemma norm_jInv_le_exp {τ : ℍ} (hτ : 1 / 2 ≤ τ.im) :
    ‖jInv τ‖ ≤ (1 + 2 ^ 75) * Real.exp (2 * π * τ.im) := by
  have herr := CKMRVDimEightKernels.norm_jInv_sub_exp_le_of_half_le hτ
  have hce : ‖cexp (-2 * π * I * (τ : ℂ))‖ = Real.exp (2 * π * τ.im) := by
    rw [Complex.norm_exp]; congr 1
    have : (-2 * π * I * (τ : ℂ)) = ((-2 * π : ℝ) : ℂ) * (I * (τ : ℂ)) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]; ring
  have hle : Real.exp (π * τ.im) ≤ Real.exp (2 * π * τ.im) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, τ.im_pos])
  have htri : ‖jInv τ‖ ≤ ‖jInv τ - cexp (-2 * π * I * (τ : ℂ))‖ +
      ‖cexp (-2 * π * I * (τ : ℂ))‖ := by
    have := norm_add_le (jInv τ - cexp (-2 * π * I * (τ : ℂ))) (cexp (-2 * π * I * (τ : ℂ)))
    rwa [sub_add_cancel] at this
  rw [hce] at htri
  nlinarith

/-- **Core bound for `K_Z`:** `‖K_Z(τ, z)‖ ‖j(τ) - j(z)‖ ≤ N e^{2π Im τ}` on `{Im ≥ 1/2}²`. -/
theorem exists_KZ_norm_mul_jInv_sub :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ τ z : ℍ, 1 / 2 ≤ τ.im → 1 / 2 ≤ z.im →
      ‖KZ τ z‖ * ‖jInv τ - jInv z‖ ≤ N * Real.exp (2 * π * τ.im) := by
  obtain ⟨B4, hB4, h4⟩ := BddH.of_jet cuspJet_E₄
  obtain ⟨B6, hB6, h6⟩ := BddH.of_jet cuspJet_E₆
  obtain ⟨Bω, hBω, hω⟩ := bddH_omega
  obtain ⟨B2, hB2, hG2⟩ := bddH_zG2
  refine ⟨B4 * B6 * (Bω * (1 + 2 ^ 75) + B2), by positivity, fun τ z hτ hz => ?_⟩
  have e := Real.exp_pos (2 * π * τ.im)
  have he1 : 1 ≤ Real.exp (2 * π * τ.im) := Real.one_le_exp (by nlinarith [Real.pi_pos])
  rcases KZ_mul_jInv_sub τ z with h | h
  · rw [← norm_mul, h, norm_mul, norm_mul]
    have hj := norm_jInv_le_exp hτ
    have hin : ‖MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.omega z * jInv τ -
        zG2 z‖ ≤ (Bω * (1 + 2 ^ 75) + B2) * Real.exp (2 * π * τ.im) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      have a1 := mul_le_mul (hω z hz) hj (norm_nonneg _) hBω
      have a2 := (hG2 z hz).trans (le_mul_of_one_le_right hB2 he1)
      calc _ ≤ Bω * ((1 + 2 ^ 75) * Real.exp (2 * π * τ.im)) +
            B2 * Real.exp (2 * π * τ.im) := add_le_add a1 a2
        _ = _ := by ring
    have a0 := mul_le_mul (h4 τ hτ) (h6 τ hτ) (norm_nonneg _) hB4
    calc ‖E₄ τ‖ * ‖E₆ τ‖ * _ ≤ (B4 * B6) * ((Bω * (1 + 2 ^ 75) + B2) *
          Real.exp (2 * π * τ.im)) := mul_le_mul a0 hin (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [h, sub_self, norm_zero, mul_zero]; positivity

/-- `P_S` through the cusp factorization of `minusForm`. -/
lemma PSKer_eq_cusp {τ w : ℍ} (hne : jInv τ ≠ jInv w) :
    PSKer τ w = -I / (1728 * π) * ((mGam w * mPls τ + mb1 w / ModularForm.discriminant w *
      (mZNum τ / ModularForm.discriminant τ)) / (jInv τ - jInv w)) := by
  unfold PSKer
  rw [minusForm_eq_cusp _ _ _ hne]
  have hd := disc_ne_zero τ
  have e1 : mP (-(theta3 τ ^ 4 + theta2 τ ^ 4))
      ((theta3 τ ^ 4) ^ 2 + (theta2 τ ^ 4) ^ 2 - 2 * (theta4 τ ^ 4) ^ 2) τ = mPls τ := by
    unfold mP mPls mQ4; ring
  have e2 : mX 0 (-(theta3 τ ^ 4 + theta2 τ ^ 4))
      ((theta3 τ ^ 4) ^ 2 + (theta2 τ ^ 4) ^ 2 - 2 * (theta4 τ ^ 4) ^ 2) τ =
        mZNum τ / ModularForm.discriminant τ := by
    unfold mX mP mZNum mPls mQ4 jInv; field_simp; ring
  rw [e1, e2]; ring

/-- **Core bound for `P_S`:** `‖P_S(τ, w)‖ ‖j(τ) - j(w)‖ ≤ N e^{π Im τ} e^{π Im w}`. -/
theorem exists_PSKer_norm_mul_jInv_sub :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ τ w : ℍ, 1 / 2 ≤ τ.im → 1 / 2 ≤ w.im →
      ‖PSKer τ w‖ * ‖jInv τ - jInv w‖ ≤
        N * Real.exp (π * τ.im) * Real.exp (π * w.im) := by
  obtain ⟨K, hK, hpieces⟩ := exists_bound_tau_pieces
  obtain ⟨Mw, hMw, hw⟩ := exists_bound_minus_w_factors
  set k := 1 / (1728 * π)
  have hk : ‖-I / (1728 * π : ℂ)‖ = k := by
    rw [norm_div, norm_neg, Complex.norm_I, norm_mul, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hk0 : 0 ≤ k := by positivity
  refine ⟨k * (Mw * K * (1 + 2 ^ 40)), by positivity, fun τ w hτ hw2 => ?_⟩
  by_cases hne : jInv τ = jInv w
  · rw [hne, sub_self, norm_zero, mul_zero]; positivity
  obtain ⟨-, e2, -, e4, -⟩ := hpieces τ hτ
  obtain ⟨wG, -, w1⟩ := hw w hw2
  have hx0 : 0 < ‖xn τ‖ := by rw [norm_xn]; exact Real.exp_pos _
  have hxα : ‖xn τ‖ * Real.exp (π * τ.im) = 1 := by rw [norm_xn, ← Real.exp_add]; simp
  set x := ‖xn τ‖
  have hα1 : 1 ≤ Real.exp (π * τ.im) := Real.one_le_exp (by nlinarith [Real.pi_pos])
  have hy0 : 0 < ‖xn w‖ := by rw [norm_xn]; exact Real.exp_pos _
  have hyβ : ‖xn w‖ * Real.exp (π * w.im) = 1 := by rw [norm_xn, ← Real.exp_add]; simp
  -- `τ`-factors
  have hdz : ‖mZNum τ / ModularForm.discriminant τ‖ ≤ K * 2 ^ 40 * Real.exp (π * τ.im) := by
    have hd := norm_disc_ge τ hτ
    rw [norm_qn_eq_xn_sq] at hd
    have hD : 0 < ‖ModularForm.discriminant τ‖ := lt_of_lt_of_le (by positivity) hd
    rw [norm_div, div_le_iff₀ hD]
    calc ‖mZNum τ‖ ≤ K * x := e4
      _ = K * 2 ^ 40 * Real.exp (π * τ.im) * ((1 / 2 ^ 40) * x ^ 2) := by
          rw [show K * 2 ^ 40 * Real.exp (π * τ.im) * ((1 / 2 ^ 40) * x ^ 2) =
            K * x * (x * Real.exp (π * τ.im)) by ring, hxα, mul_one]
      _ ≤ K * 2 ^ 40 * Real.exp (π * τ.im) * ‖ModularForm.discriminant τ‖ := by gcongr
  have hpl : ‖mPls τ‖ ≤ K * Real.exp (π * τ.im) := by
    have hx1 : x ≤ 1 := norm_xn_le_one hτ
    calc ‖mPls τ‖ ≤ K * x := e2
      _ ≤ K * 1 := by gcongr
      _ ≤ K * Real.exp (π * τ.im) := by gcongr
  have hN0 : ‖mGam w * mPls τ + mb1 w / ModularForm.discriminant w *
      (mZNum τ / ModularForm.discriminant τ)‖ * ‖xn w‖ ≤
        Mw * K * (1 + 2 ^ 40) * Real.exp (π * τ.im) := by
    refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) hy0.le).trans ?_
    simp only [norm_mul]
    have a1 := mul_le_mul wG hpl (norm_nonneg _) hMw
    have a2 := mul_le_mul w1 hdz (norm_nonneg _) hMw
    have e : Mw * K * (1 + 2 ^ 40) * Real.exp (π * τ.im) =
        Mw * (K * Real.exp (π * τ.im)) + Mw * (K * 2 ^ 40 * Real.exp (π * τ.im)) := by ring
    linarith
  have hN : ‖mGam w * mPls τ + mb1 w / ModularForm.discriminant w *
      (mZNum τ / ModularForm.discriminant τ)‖ ≤
        Mw * K * (1 + 2 ^ 40) * Real.exp (π * τ.im) * Real.exp (π * w.im) := by
    have h1 := mul_le_mul_of_nonneg_right hN0 (Real.exp_pos (π * w.im)).le
    rwa [mul_assoc _ ‖xn w‖, hyβ, mul_one] at h1
  have hu : jInv τ - jInv w ≠ 0 := sub_ne_zero.mpr hne
  rw [PSKer_eq_cusp hne, norm_mul, hk, norm_div, mul_assoc,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)]
  calc k * _ ≤ k * (Mw * K * (1 + 2 ^ 40) * Real.exp (π * τ.im) * Real.exp (π * w.im)) :=
        mul_le_mul_of_nonneg_left hN hk0
    _ = _ := by ring

/-- The three `j`-denominator bounds a strip kernel needs, from `c (e^{2π Im τ} + e^{2π Im z}) ≤
‖j(τ) - j(z)‖`: bounded, `O(e^{2π Im τ} e^{-π Im z})`, and `O(e^{π Im τ} e^{-π Im z})` above `τ`. -/
def StripDenBound (K : ℍ → ℍ → ℂ) (N : ℝ) : Prop :=
  0 ≤ N ∧ ∀ c : ℝ, 0 < c → ∀ τ z : ℍ, 1 / 2 ≤ τ.im → 1 / 2 ≤ z.im →
    c * (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im)) ≤ ‖jInv τ - jInv z‖ →
    ‖K τ z‖ ≤ N / c ∧
    ‖K τ z‖ ≤ N / c * Real.exp (2 * π * τ.im) * Real.exp (-π * z.im) ∧
    (τ.im ≤ z.im → ‖K τ z‖ ≤ N / c * Real.exp (π * τ.im) * Real.exp (-π * z.im))

private lemma exp_two_pi_sq (y : ℝ) : Real.exp (2 * π * y) = Real.exp (π * y) ^ 2 := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

private lemma exp_neg_pi_inv (y : ℝ) : Real.exp (-π * y) = (Real.exp (π * y))⁻¹ := by
  rw [← Real.exp_neg]; congr 1; ring

theorem exists_stripDenBound_KZ : ∃ N, StripDenBound KZ N := by
  obtain ⟨N, hN, hK⟩ := exists_KZ_norm_mul_jInv_sub
  refine ⟨N, hN, fun c hc τ z hτ hz hu => ?_⟩
  have h := hK τ z hτ hz
  rw [exp_two_pi_sq, exp_two_pi_sq] at hu
  rw [exp_two_pi_sq] at h
  rw [exp_two_pi_sq, exp_neg_pi_inv]
  set α := Real.exp (π * τ.im)
  set β := Real.exp (π * z.im)
  have hα : 1 ≤ α := Real.one_le_exp (by nlinarith [Real.pi_pos])
  have hβ : 1 ≤ β := Real.one_le_exp (by nlinarith [Real.pi_pos])
  set v := ‖KZ τ z‖
  have hv : 0 ≤ v := norm_nonneg _
  -- `v c (α² + β²) ≤ N α²`
  have key : v * (c * (α ^ 2 + β ^ 2)) ≤ N * α ^ 2 :=
    (mul_le_mul_of_nonneg_left hu hv).trans h
  have hβ0 : 0 < β := by linarith
  have hvc : 0 ≤ v * c := mul_nonneg hv hc.le
  have e : v * (c * (α ^ 2 + β ^ 2)) = v * c * α ^ 2 + v * c * β ^ 2 := by ring
  have p1 : 0 ≤ v * c * α ^ 2 := mul_nonneg hvc (sq_nonneg α)
  have p2 : 0 ≤ v * c * β ^ 2 := mul_nonneg hvc (sq_nonneg β)
  have hNb : 0 ≤ N * β ^ 2 := mul_nonneg hN (sq_nonneg β)
  have h2K : v * c * β ^ 2 ≤ N * α ^ 2 := by linarith
  have hββ : v * c * β ≤ v * c * β ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hβ0.le hβ) hvc
  refine ⟨?_, ?_, fun hle => ?_⟩
  · rw [le_div_iff₀ hc]
    have : v * c * (α ^ 2 + β ^ 2) ≤ N * (α ^ 2 + β ^ 2) := by
      have e' : v * c * (α ^ 2 + β ^ 2) = v * (c * (α ^ 2 + β ^ 2)) := by ring
      linarith
    exact le_of_mul_le_mul_right this (by positivity)
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc, ← div_eq_mul_inv,
      le_div_iff₀ hβ0]
    linarith
  · have hαβ : α ≤ β := Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc, ← div_eq_mul_inv,
      le_div_iff₀ hβ0]
    have hNα : N * α ^ 2 ≤ N * α * β := by
      rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hαβ (by linarith)) hN
    have : v * c * β * β ≤ N * α * β := by
      have e2 : v * c * β * β = v * c * β ^ 2 := by ring
      linarith
    exact le_of_mul_le_mul_right this hβ0

theorem exists_stripDenBound_PSKer : ∃ N, StripDenBound PSKer N := by
  obtain ⟨N, hN, hK⟩ := exists_PSKer_norm_mul_jInv_sub
  refine ⟨N, hN, fun c hc τ z hτ hz hu => ?_⟩
  have h := hK τ z hτ hz
  rw [exp_two_pi_sq, exp_two_pi_sq] at hu
  rw [exp_two_pi_sq, exp_neg_pi_inv]
  set α := Real.exp (π * τ.im)
  set β := Real.exp (π * z.im)
  have hα : 1 ≤ α := Real.one_le_exp (by nlinarith [Real.pi_pos])
  have hβ : 1 ≤ β := Real.one_le_exp (by nlinarith [Real.pi_pos])
  set v := ‖PSKer τ z‖
  have hv : 0 ≤ v := norm_nonneg _
  have key : v * (c * (α ^ 2 + β ^ 2)) ≤ N * α * β :=
    (mul_le_mul_of_nonneg_left hu hv).trans h
  have hβ0 : 0 < β := by linarith
  have h2 : v * c * β ≤ N * α := by
    have e : v * (c * (α ^ 2 + β ^ 2)) = v * c * α ^ 2 + v * c * β * β := by ring
    have p : 0 ≤ v * c * α ^ 2 := by positivity
    have : v * c * β * β ≤ N * α * β := by linarith
    exact le_of_mul_le_mul_right this hβ0
  have h3 : N * α ≤ N * α ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hN
  refine ⟨?_, ?_, fun _ => ?_⟩
  · rw [le_div_iff₀ hc]
    have : v * c * (α ^ 2 + β ^ 2) ≤ N * (α ^ 2 + β ^ 2) := by
      nlinarith [sq_nonneg (α - β)]
    exact le_of_mul_le_mul_right this (by positivity)
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc, ← div_eq_mul_inv,
      le_div_iff₀ hβ0]
    linarith
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc, ← div_eq_mul_inv,
      le_div_iff₀ hβ0]
    linarith

/-- For `Im τ ≥ 1`, every `SL(2, ℤ)`-orbit point of `τ` with imaginary part `> 1` has the same
imaginary part as `τ`. -/
private lemma im_smul_eq_of_one_lt {τ : ℍ} (hτ : 1 ≤ τ.im) (γ : SL(2, ℤ))
    (h : 1 < (γ • τ).im) : (γ • τ).im = τ.im := by
  obtain ⟨hDpos, -, him⟩ := sl2z_re_im_eq γ τ
  rw [him] at h ⊢
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have hd := γ.2; rw [Matrix.det_fin_two] at hd; exact hd
  have hτpos := τ.im_pos
  rcases eq_or_ne (γ 1 0) 0 with hc | hc
  · have hd1 : γ 0 0 * γ 1 1 = 1 := by rw [hc] at hdet; simpa using hdet
    have hd : γ 1 1 = 1 ∨ γ 1 1 = -1 := Int.eq_one_or_neg_one_of_mul_eq_one' hd1 |>.elim
      (fun h => Or.inl h.2) (fun h => Or.inr h.2)
    have hD : ((γ 1 0 : ℤ) * τ.re + (γ 1 1 : ℤ)) ^ 2 + ((γ 1 0 : ℤ) * τ.im) ^ 2 = (1 : ℝ) := by
      rcases hd with hd | hd <;> simp [hc, hd]
    simp only [hD, div_one]
  · exfalso
    have hc1 : (1 : ℝ) ≤ ((γ 1 0 : ℤ) : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ (γ 1 0) ^ 2 := by
        have := Int.one_le_abs hc
        nlinarith [sq_abs (γ 1 0), abs_nonneg (γ 1 0)]
      exact_mod_cast this
    have hDge : τ.im ^ 2 ≤ ((γ 1 0 : ℤ) * τ.re + (γ 1 1 : ℤ)) ^ 2 + ((γ 1 0 : ℤ) * τ.im) ^ 2 := by
      nlinarith [sq_nonneg (((γ 1 0 : ℤ) : ℝ) * τ.re + (γ 1 1 : ℤ)), sq_nonneg τ.im]
    rw [lt_div_iff₀ hDpos] at h
    nlinarith

/-- A point `i t` with `t > 1` is orbit-disjoint from `τ` when `Im τ ≥ 1` and `Re τ ∉ ℤ`. -/
private lemma imPt_orbit_disjoint_of_re {τ : ℍ} (hτ : 1 ≤ τ.im) (hre : ∀ m : ℤ, τ.re ≠ m)
    {t : ℝ} (ht : 0 < t) (ht1 : 1 < t) (γ : SL(2, ℤ)) : imPt t ht ≠ γ • τ := by
  intro heq
  have h1 : (γ • τ).im = t := by rw [← heq]; simp [imPt]
  have hγ : (γ • τ).im = τ.im := im_smul_eq_of_one_lt hτ γ (h1 ▸ ht1)
  obtain ⟨hDpos, hre_eq, him⟩ := sl2z_re_im_eq γ τ
  rw [him] at hγ
  have hD1 : ((γ 1 0 : ℤ) * τ.re + (γ 1 1 : ℤ)) ^ 2 + ((γ 1 0 : ℤ) * τ.im) ^ 2 = (1 : ℝ) := by
    have h2 := (div_eq_iff hDpos.ne').mp hγ
    have h3 : τ.im * 1 = τ.im * (((γ 1 0 : ℤ) * τ.re + (γ 1 1 : ℤ)) ^ 2 +
        ((γ 1 0 : ℤ) * τ.im) ^ 2) := by linarith
    exact (mul_left_cancel₀ τ.im_pos.ne' h3).symm
  have hc : (γ 1 0 : ℝ) = 0 := by
    by_contra hc
    have hc1 : (1 : ℝ) ≤ ((γ 1 0 : ℤ) : ℝ) ^ 2 := by
      have hc' : γ 1 0 ≠ 0 := fun h => hc (by simp [h])
      have : (1 : ℤ) ≤ (γ 1 0) ^ 2 := by
        have := Int.one_le_abs hc'
        nlinarith [sq_abs (γ 1 0), abs_nonneg (γ 1 0)]
      exact_mod_cast this
    nlinarith [sq_nonneg (((γ 1 0 : ℤ) : ℝ) * τ.re + (γ 1 1 : ℤ)), τ.im_pos]
  have hre0 : (γ • τ).re = 0 := by rw [← heq]; simp [imPt]
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have hd := γ.2; rw [Matrix.det_fin_two] at hd; exact hd
  have hcZ : γ 1 0 = 0 := by exact_mod_cast hc
  have hd1 : γ 0 0 * γ 1 1 = 1 := by rw [hcZ] at hdet; simpa using hdet
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd1 with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · rw [hre_eq] at hre0
    simp only [hc, ha, hd, zero_mul, zero_add, Int.cast_one, one_mul, mul_one] at hre0
    apply hre (-(γ 0 1)); push_cast; nlinarith
  · rw [hre_eq] at hre0
    simp only [hc, ha, hd, zero_mul, zero_add, Int.cast_neg, Int.cast_one] at hre0
    apply hre (γ 0 1); field_simp at hre0; linarith

/-- On the line `Im w = 1`, `S • w` is orbit-disjoint from every `τ` with `Im τ ≥ 11/10`. -/
private lemma S_line_one_orbit_disjoint {τ w : ℍ} (hτ : 11 / 10 ≤ τ.im) (hw : w.im = 1)
    (γ : SL(2, ℤ)) : ModularGroup.S • w ≠ γ • τ := by
  intro heq
  have hw' : w = (ModularGroup.S⁻¹ * γ) • τ := by rw [mul_smul, ← heq, inv_smul_smul]
  exact orbit_disjoint_of_im_between_hi hτ (by rw [hw]; norm_num) (by rw [hw]; norm_num) _ hw'

/-- Orbit-disjointness of the `hi` detour contour from `τ` in the centre strip. -/
private lemma hi_detour_orbit_disjoint {τ : ℍ} (hre : |τ.re| ≤ 2 / 25) (him : 11 / 10 ≤ τ.im)
    {Ytop : ℝ} (hYtop : τ.im < Ytop) (z : ℍ)
    (hz : z.im = 1 ∨ (z.re = -1 / 3 ∧ 1 ≤ z.im) ∨ Ytop ≤ z.im) (γ : SL(2, ℤ)) :
    z ≠ γ • τ := by
  rcases hz with hz | ⟨hz1, hz2⟩ | hz
  · exact orbit_disjoint_of_im_between_hi him (by rw [hz]; norm_num) (by rw [hz]; norm_num) γ
  · intro heq
    have := orbit_in_center_rect_hi hre him (w := z) (by rw [hz1]; norm_num) (by linarith) heq
    have h2 := abs_le.mp hre
    rw [this] at hz1
    linarith [h2.1]
  · intro heq
    have h1 : (γ • τ).im = τ.im := im_smul_eq_of_one_lt (by linarith) γ (by rw [← heq]; linarith)
    rw [← heq] at h1
    linarith

private lemma strip_re_ne_int {τ : ℍ} (h0 : 0 < τ.re) (h1 : τ.re < 1) : ∀ m : ℤ, τ.re ≠ m := by
  intro m hm
  have h0' : (0 : ℤ) < m := by exact_mod_cast hm ▸ h0
  have h1' : m < 1 := by exact_mod_cast hm ▸ h1
  omega

private lemma strip_ray_orbit_disjoint {τ z : ℍ} (him : 11 / 10 ≤ τ.im)
    (hre : ∀ m : ℤ, τ.re ≠ m) (hz0 : z.re = 0) (hz1 : 1 ≤ z.im) (γ : SL(2, ℤ)) :
    z ≠ γ • τ := by
  rcases lt_or_ge z.im (11 / 10) with h | h
  · exact orbit_disjoint_of_im_between_hi him (by linarith) h γ
  · have hz : z = imPt z.im z.im_pos :=
      UpperHalfPlane.ext (by
        apply Complex.ext <;> simp [hz0])
    rw [hz]
    exact imPt_orbit_disjoint_of_re (by linarith) hre z.im_pos (by linarith) γ

private lemma exists_denom_ray {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ τ : ℍ, a ≤ τ.re → τ.re ≤ b → 11 / 10 ≤ τ.im →
      ∀ (t : ℝ) (ht : 0 < t), 1 < t → DenomLowerBound c τ (imPt t ht) := by
  set δ₀ : ℝ := min (min a (1 - b)) (1 / 2)
  have hδ₀ : 0 < δ₀ := lt_min (lt_min ha (by linarith)) (by norm_num)
  obtain ⟨c, hc, hD⟩ := exists_denom_bounds_on_strips (a₁ := a) (b₁ := b) (y₁ := 11 / 10)
    (a₂ := 0) (b₂ := 0) (y₂ := 1) (δ₀ := δ₀) (by norm_num) (by norm_num) hδ₀ (min_le_right _ _)
    (fun τ z ha1 hb1 hy1 ha2 hb2 hy2 γ =>
      strip_ray_orbit_disjoint hy1 (strip_re_ne_int (by linarith) (by linarith))
        (le_antisymm hb2 ha2) hy2 γ)
    (fun τ z ha1 hb1 hy1 ha2 hb2 hy2 m => by
      have hz : z.re = 0 := le_antisymm hb2 ha2
      rw [hz, zero_sub]
      have e1 : δ₀ ≤ a := (min_le_left _ _).trans (min_le_left _ _)
      have e2 : δ₀ ≤ 1 - b := (min_le_left _ _).trans (min_le_right _ _)
      rcases le_or_gt 0 m with hm | hm
      · have hm' : (0 : ℝ) ≤ m := by exact_mod_cast hm
        rw [abs_of_neg (by linarith)]; linarith
      · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
        rw [abs_of_pos (by linarith)]; linarith)
  exact ⟨c, hc, fun τ h1 h2 h3 t ht ht1 => hD τ _ h1 h2 h3 (by simp) (by simp) (by simp; linarith)⟩

/-- Denominator bounds for `τ` near the axis and `z` on the left detour (or above it). -/
private lemma exists_denom_detour {R : ℝ} (hR : 2 ≤ R) :
    ∃ c : ℝ, 0 < c ∧ ∀ τ : ℍ, |τ.re| ≤ 2 / 25 → 11 / 10 ≤ τ.im → τ.im ≤ R → ∀ z : ℍ,
      (z ∈ boxSet (-1 / 3) 0 1 1 ∪ boxSet (-1 / 3) (-1 / 3) 1 (R + 1) ∨
        (-1 / 3 ≤ z.re ∧ z.re ≤ 0 ∧ R + 1 ≤ z.im)) → DenomLowerBound c τ z := by
  obtain ⟨c₁, hc₁, h₁⟩ := exists_denom_bounds_compact_z (a₁ := -2 / 25) (b₁ := 2 / 25)
    (y₁ := 11 / 10) (K_z := boxSet (-1 / 3) 0 1 1 ∪ boxSet (-1 / 3) (-1 / 3) 1 (R + 1))
    (by norm_num) ((isCompact_boxSet one_pos).union (isCompact_boxSet one_pos))
    (fun z hz => by rcases hz with hz | hz <;> linarith [hz.2.2.1])
    (fun τ ha hb hy z hz γ => hi_detour_orbit_disjoint (abs_le.mpr ⟨by linarith, hb⟩) hy
      (Ytop := τ.im + 1) (by linarith) z (by
        rcases hz with hz | hz
        · exact Or.inl (le_antisymm hz.2.2.2 hz.2.2.1)
        · exact Or.inr (Or.inl ⟨le_antisymm hz.2.1 hz.1, hz.2.2.1⟩)) γ)
  obtain ⟨c₂, hc₂, h₂⟩ := exists_denom_bounds_compact_tau
    (K_τ := boxSet (-2 / 25) (2 / 25) (11 / 10) R)
    (isCompact_boxSet (by norm_num)) (fun τ hτ => by linarith [hτ.2.2.1])
    (a₂ := -1 / 3) (b₂ := 0) (y₂ := R + 1) (by linarith)
    (fun τ hτ z _ _ hy γ => hi_detour_orbit_disjoint (abs_le.mpr ⟨by linarith [hτ.1], hτ.2.1⟩)
      hτ.2.2.1 (Ytop := R + 1) (by linarith [hτ.2.2.2]) z (Or.inr (Or.inr hy)) γ)
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun τ hre h1 h2 z hz => ?_⟩
  obtain ⟨ha, hb⟩ := abs_le.mp hre
  rcases hz with hz | ⟨e1, e2, e3⟩
  · exact (h₁ τ (by linarith) hb h1 z hz).mono (min_le_left _ _)
  · exact (h₂ τ ⟨by linarith, hb, h1, h2⟩ z e1 e2 e3).mono (min_le_right _ _)

/-- Height-uniform denominator bounds near the axis, on the left-detoured contour: the base
segment, the line `Re z = -1/3`, and everything at least `M₀` above `τ`. -/
private lemma exists_denom_detour_unif :
    ∃ M₀ c : ℝ, 1 ≤ M₀ ∧ 0 < c ∧ ∀ τ : ℍ, |τ.re| ≤ 2 / 25 → 11 / 10 ≤ τ.im → ∀ z : ℍ,
      (z ∈ boxSet (-1 / 3) 0 1 1 ∨ (z.re = -1 / 3 ∧ 1 ≤ z.im) ∨ τ.im + M₀ ≤ z.im) →
        DenomLowerBound c τ z := by
  obtain ⟨c₁, hc₁, h₁⟩ := exists_denom_bounds_compact_z (a₁ := -2 / 25) (b₁ := 2 / 25)
    (y₁ := 11 / 10) (K_z := boxSet (-1 / 3) 0 1 1)
    (by norm_num) (isCompact_boxSet one_pos)
    (fun z hz => by linarith [hz.2.2.1])
    (fun τ ha hb hy z hz γ => hi_detour_orbit_disjoint (abs_le.mpr ⟨by linarith, hb⟩) hy
      (Ytop := τ.im + 1) (by linarith) z (Or.inl (le_antisymm hz.2.2.2 hz.2.2.1)) γ)
  obtain ⟨c₂, hc₂, h₂⟩ := exists_denom_bounds_on_strips (a₁ := -2 / 25) (b₁ := 2 / 25)
    (y₁ := 11 / 10) (a₂ := -1 / 3) (b₂ := -1 / 3) (y₂ := 1) (δ₀ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun τ z ha1 hb1 hy1 ha2 hb2 hy2 γ => hi_detour_orbit_disjoint
      (abs_le.mpr ⟨by linarith, hb1⟩) hy1 (Ytop := τ.im + 1) (by linarith) z
      (Or.inr (Or.inl ⟨le_antisymm hb2 ha2, hy2⟩)) γ)
    (fun τ z ha1 hb1 hy1 ha2 hb2 hy2 m => by
      have hz : z.re = -1 / 3 := le_antisymm hb2 ha2
      rw [hz]
      rcases le_or_gt 0 m with hm | hm
      · have hm' : (0 : ℝ) ≤ m := by exact_mod_cast hm
        rw [abs_of_neg (by linarith)]; linarith
      · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
        rw [abs_of_pos (by linarith)]; linarith)
  obtain ⟨M₀, c₃, hM₀, hc₃, h₃⟩ := exists_denom_bounds_high_z
  refine ⟨M₀, min c₁ (min c₂ c₃), hM₀, lt_min hc₁ (lt_min hc₂ hc₃),
    fun τ hre h1 z hz => ?_⟩
  obtain ⟨ha, hb⟩ := abs_le.mp hre
  rcases hz with hz | ⟨e1, e2⟩ | hz
  · exact (h₁ τ (by linarith) hb h1 z hz).mono (min_le_left _ _)
  · exact (h₂ τ z (by linarith) hb h1 e1.ge e1.le e2).mono
      ((min_le_right _ _).trans (min_le_left _ _))
  · exact (h₃ τ z (by linarith) hz).mono ((min_le_right _ _).trans (min_le_right _ _))

private lemma ofComplex_line_one_re_im (x : ℝ) :
    (ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I)).re = x ∧
      (ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I)).im = 1 := by
  have hpos : 0 < ((x : ℂ) + ((1 : ℝ) : ℂ) * I).im := by simp
  have hw : ((ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I) : ℍ) : ℂ) =
      (x : ℂ) + ((1 : ℝ) : ℂ) * I := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hpos]
  constructor
  · change ((ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I) : ℍ) : ℂ).re = x; rw [hw]; simp
  · change ((ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I) : ℍ) : ℂ).im = 1; rw [hw]; simp

private lemma im_S_smul_of_line {w : ℍ} (hw : w.im = 1) (hre : |w.re| ≤ 1) :
    1 / 2 ≤ (ModularGroup.S • w).im := by
  have hSim : (ModularGroup.S • w).im = w.im / (w.re ^ 2 + w.im ^ 2) := by
    rw [UpperHalfPlane.modular_S_smul]
    change ((-(w : ℂ))⁻¹).im = _
    rw [Complex.inv_im, Complex.neg_im, neg_neg, Complex.normSq_neg, Complex.normSq_apply]
    simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, sq]
  rw [hSim, hw]
  have : w.re ^ 2 ≤ 1 := by
    have := abs_le.mp hre; nlinarith
  rw [le_div_iff₀ (by positivity)]; nlinarith

/-- Uniform bound on the `S`-image of the height-`1` segment, any strip `a ≤ Re τ ≤ b`. -/
theorem StripDenBound.line_unif {K : ℍ → ℍ → ℂ} {N : ℝ} (hK : StripDenBound K N) (a b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, a ≤ τ.re → τ.re ≤ b → 11 / 10 ≤ τ.im →
      ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
        ‖K τ (ModularGroup.S • ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I))‖ ≤ C := by
  have hcont : Continuous (fun z : ℍ => ModularGroup.S • z) :=
    continuous_const_smul (ModularGroup.S : GL (Fin 2) ℝ)
  have hSim : ∀ z ∈ boxSet (-1) 1 1 1, 1 / 2 ≤ (ModularGroup.S • z).im := fun z hz =>
    im_S_smul_of_line (le_antisymm hz.2.2.2 hz.2.2.1) (abs_le.mpr ⟨hz.1, hz.2.1⟩)
  obtain ⟨c, hc, hD⟩ := exists_denom_bounds_compact_z (a₁ := a) (b₁ := b) (y₁ := 11 / 10)
    (K_z := (fun z : ℍ => ModularGroup.S • z) '' boxSet (-1) 1 1 1) (by norm_num)
    ((isCompact_boxSet one_pos).image hcont)
    (fun z ⟨w, hw, hwz⟩ => hwz ▸ hSim w hw)
    (fun τ _ _ hy z ⟨w, hw, hwz⟩ γ => hwz ▸
      S_line_one_orbit_disjoint hy (le_antisymm hw.2.2.2 hw.2.2.1) γ)
  refine ⟨N / c + 1, by have := hK.1; positivity, fun τ h1 h2 h3 x hx1 hx2 => ?_⟩
  obtain ⟨hre, him⟩ := ofComplex_line_one_re_im x
  have hw : ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I) ∈ boxSet (-1) 1 1 1 :=
    ⟨by rw [hre]; exact hx1, by rw [hre]; exact hx2, him.ge, him.le⟩
  have hb := (hK.2 c hc τ _ (by linarith) (hSim _ hw) (hD τ h1 h2 h3 _ ⟨_, hw, rfl⟩).1).1
  linarith

theorem StripDenBound.ray_bd {K : ℍ → ℍ → ℂ} {N : ℝ} (hK : StripDenBound K N) {a b T : ℝ}
    (ha : 0 < a) (hb : b < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, a ≤ τ.re → τ.re ≤ b → 11 / 10 ≤ τ.im → τ.im ≤ T →
      ∀ (t : ℝ) (ht : 0 < t), 1 < t → ‖K τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) := by
  obtain ⟨c, hc, hD⟩ := exists_denom_ray ha hb
  have hN := hK.1
  refine ⟨N / c * Real.exp (2 * π * T) + 1, by positivity,
    fun τ h1 h2 h3 h4 t ht ht1 => ?_⟩
  have hb := (hK.2 c hc τ (imPt t ht) (by linarith) (by simp; linarith)
    (hD τ h1 h2 h3 t ht ht1).1).2.1
  simp only [imPt_im] at hb
  refine hb.trans ?_
  have hT : Real.exp (2 * π * τ.im) ≤ Real.exp (2 * π * T) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have he := Real.exp_pos (-π * t)
  have hNc : 0 ≤ N / c := by positivity
  calc N / c * Real.exp (2 * π * τ.im) * Real.exp (-π * t)
      ≤ N / c * Real.exp (2 * π * T) * Real.exp (-π * t) := by gcongr
    _ ≤ (N / c * Real.exp (2 * π * T) + 1) * Real.exp (-π * t) := by gcongr; linarith

theorem StripDenBound.line_bd_any {K : ℍ → ℍ → ℂ} {N : ℝ} (hK : StripDenBound K N)
    (a b T : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, a ≤ τ.re → τ.re ≤ b → 11 / 10 ≤ τ.im → τ.im ≤ T →
      ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
        ‖K τ (ModularGroup.S • ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I))‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := hK.line_unif a b
  exact ⟨C, hC, fun τ h1 h2 h3 _ => h τ h1 h2 h3⟩

theorem StripDenBound.detour_bd {K : ℍ → ℍ → ℂ} {N : ℝ} (hK : StripDenBound K N) (R : ℝ)
    (hR : 2 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, |τ.re| ≤ 2 / 25 → 11 / 10 ≤ τ.im → τ.im ≤ R → ∀ z : ℍ,
      (z ∈ boxSet (-1 / 3) 0 1 1 ∪ boxSet (-1 / 3) (-1 / 3) 1 (R + 1) ∨
        (-1 / 3 ≤ z.re ∧ z.re ≤ 0 ∧ R + 1 ≤ z.im)) → ‖K τ z‖ ≤ C * Real.exp (-π * z.im) := by
  obtain ⟨c, hc, hD⟩ := exists_denom_detour hR
  have hN := hK.1
  refine ⟨N / c * Real.exp (2 * π * R) + 1, by positivity, fun τ hre h1 h2 z hz => ?_⟩
  have hzim : 1 / 2 ≤ z.im := by
    rcases hz with (hz | hz) | hz
    · linarith [hz.2.2.1]
    · linarith [hz.2.2.1]
    · linarith [hz.2.2]
  have hb := (hK.2 c hc τ z (by linarith) hzim (hD τ hre h1 h2 z hz).1).2.1
  refine hb.trans ?_
  have hT : Real.exp (2 * π * τ.im) ≤ Real.exp (2 * π * R) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have he := Real.exp_pos (-π * z.im)
  have hNc : 0 ≤ N / c := by positivity
  calc N / c * Real.exp (2 * π * τ.im) * Real.exp (-π * z.im)
      ≤ N / c * Real.exp (2 * π * R) * Real.exp (-π * z.im) := by gcongr
    _ ≤ (N / c * Real.exp (2 * π * R) + 1) * Real.exp (-π * z.im) := by gcongr; linarith

theorem StripDenBound.unif {K : ℍ → ℍ → ℂ} {N : ℝ} (hK : StripDenBound K N) {a b : ℝ}
    (ha : 0 < a) (hb : b < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, a ≤ τ.re → τ.re ≤ b → 11 / 10 ≤ τ.im →
      (∀ (t : ℝ) (ht : 0 < t), 1 < t → ‖K τ (imPt t ht)‖ ≤ C ∧
        (τ.im ≤ t → ‖K τ (imPt t ht)‖ ≤ C * Real.exp (π * τ.im) * Real.exp (-π * t))) ∧
      ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
        ‖K τ (ModularGroup.S • ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I))‖ ≤ C := by
  obtain ⟨c, hc, hD⟩ := exists_denom_ray ha hb
  obtain ⟨CL, hCL, hL⟩ := hK.line_unif a b
  have hN := hK.1
  have hNc : 0 ≤ N / c := by positivity
  refine ⟨N / c + CL, by positivity, fun τ h1 h2 h3 => ⟨fun t ht ht1 => ?_,
    fun x hx1 hx2 => (hL τ h1 h2 h3 x hx1 hx2).trans (by linarith)⟩⟩
  have hb := hK.2 c hc τ (imPt t ht) (by linarith) (by simp; linarith)
    (hD τ h1 h2 h3 t ht ht1).1
  simp only [imPt_im] at hb
  refine ⟨hb.1.trans (by linarith), fun hle => (hb.2.2 hle).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
    (Real.exp_pos _).le) (Real.exp_pos _).le

theorem StripDenBound.detour_unif {K : ℍ → ℍ → ℂ} {N : ℝ} (hK : StripDenBound K N) :
    ∃ M₀ C : ℝ, 1 ≤ M₀ ∧ 0 < C ∧ ∀ τ : ℍ, |τ.re| ≤ 2 / 25 → 11 / 10 ≤ τ.im →
      (∀ z : ℍ, (z ∈ boxSet (-1 / 3) 0 1 1 ∨ (z.re = -1 / 3 ∧ 1 ≤ z.im) ∨ τ.im + M₀ ≤ z.im) →
        ‖K τ z‖ ≤ C ∧
          (τ.im ≤ z.im → ‖K τ z‖ ≤ C * Real.exp (π * τ.im) * Real.exp (-π * z.im))) ∧
      ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
        ‖K τ (ModularGroup.S • ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I))‖ ≤ C := by
  obtain ⟨M₀, c, hM₀, hc, hD⟩ := exists_denom_detour_unif
  obtain ⟨CL, hCL, hL⟩ := hK.line_unif (-(2 / 25)) (2 / 25)
  have hN := hK.1
  have hNc : 0 ≤ N / c := by positivity
  refine ⟨M₀, N / c + CL, hM₀, by positivity, fun τ hre h1 => ⟨fun z hz => ?_,
    fun x hx1 hx2 => (hL τ (abs_le.mp hre).1 (abs_le.mp hre).2 h1 x hx1 hx2).trans
      (by linarith)⟩⟩
  have hz2 : 1 / 2 ≤ z.im := by
    rcases hz with hz | ⟨-, hz⟩ | hz
    · linarith [hz.2.2.1]
    · linarith
    · linarith
  have hb := hK.2 c hc τ z (by linarith) hz2 (hD τ hre h1 z hz).1
  refine ⟨hb.1.trans (by linarith), fun hle => (hb.2.2 hle).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
    (Real.exp_pos _).le) (Real.exp_pos _).le

/-- The strip-kernel inputs of the dimension-`24` construction (request R1), field for field:
holomorphy off the orbit, and the ray, line, detour and height-uniform bounds. -/
structure StripKernelBounds (K : ℍ → ℍ → ℂ) : Prop where
  diff_z : ∀ {τ z : ℍ}, (∀ γ : SL(2, ℤ), z ≠ γ • τ) →
    DifferentiableAt ℂ (fun w => K τ (ofComplex w)) (z : ℂ)
  diff_tau : ∀ {τ z : ℍ}, (∀ γ : SL(2, ℤ), z ≠ γ • τ) →
    DifferentiableAt ℂ (fun w => K (ofComplex w) z) (τ : ℂ)
  ray_bd : ∀ {a b T : ℝ}, 0 < a → b < 1 → ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, a ≤ τ.re → τ.re ≤ b →
    11 / 10 ≤ τ.im → τ.im ≤ T → ∀ (t : ℝ) (ht : 0 < t), 1 < t →
      ‖K τ (imPt t ht)‖ ≤ C * Real.exp (-π * t)
  line_bd_any : ∀ a b T : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, a ≤ τ.re → τ.re ≤ b →
    11 / 10 ≤ τ.im → τ.im ≤ T → ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
      ‖K τ (ModularGroup.S • ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I))‖ ≤ C
  detour_bd : ∀ R : ℝ, 2 ≤ R → ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, |τ.re| ≤ 2 / 25 → 11 / 10 ≤ τ.im →
    τ.im ≤ R → ∀ z : ℍ, (z ∈ boxSet (-1 / 3) 0 1 1 ∪ boxSet (-1 / 3) (-1 / 3) 1 (R + 1) ∨
      (-1 / 3 ≤ z.re ∧ z.re ≤ 0 ∧ R + 1 ≤ z.im)) → ‖K τ z‖ ≤ C * Real.exp (-π * z.im)
  unif : ∀ {a b : ℝ}, 0 < a → b < 1 → ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, a ≤ τ.re → τ.re ≤ b →
    11 / 10 ≤ τ.im →
    (∀ (t : ℝ) (ht : 0 < t), 1 < t → ‖K τ (imPt t ht)‖ ≤ C ∧
      (τ.im ≤ t → ‖K τ (imPt t ht)‖ ≤ C * Real.exp (π * τ.im) * Real.exp (-π * t))) ∧
    ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
      ‖K τ (ModularGroup.S • ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I))‖ ≤ C
  detour_unif : ∃ M₀ C : ℝ, 1 ≤ M₀ ∧ 0 < C ∧ ∀ τ : ℍ, |τ.re| ≤ 2 / 25 → 11 / 10 ≤ τ.im →
    (∀ z : ℍ, (z ∈ boxSet (-1 / 3) 0 1 1 ∨ (z.re = -1 / 3 ∧ 1 ≤ z.im) ∨ τ.im + M₀ ≤ z.im) →
      ‖K τ z‖ ≤ C ∧
        (τ.im ≤ z.im → ‖K τ z‖ ≤ C * Real.exp (π * τ.im) * Real.exp (-π * z.im))) ∧
    ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
      ‖K τ (ModularGroup.S • ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I))‖ ≤ C

/-- R1, plus sector: all strip-kernel inputs for `K_Z`. -/
theorem stripKernelBounds_KZ : StripKernelBounds KZ := by
  obtain ⟨N, h⟩ := exists_stripDenBound_KZ
  exact ⟨KZ_diff_z, KZ_diff_tau, h.ray_bd, h.line_bd_any, h.detour_bd, h.unif,
    h.detour_unif⟩

/-- R1, minus sector: all strip-kernel inputs for `P_S`. -/
theorem stripKernelBounds_PSKer : StripKernelBounds PSKer := by
  obtain ⟨N, h⟩ := exists_stripDenBound_PSKer
  exact ⟨PSKer_diff_z, PSKer_diff_tau, h.ray_bd, h.line_bd_any, h.detour_bd, h.unif,
    h.detour_unif⟩

end

end MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels
