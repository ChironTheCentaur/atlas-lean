/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12TailHS3D
public import MathlibExt.Analysis.InnerProductSpace.ReferenceOperator
import Mathlib

/-!
# The reference operator `𝒮 = ℒ_τ 𝒯₀ ℒ_τ + ℋ_τ 𝒯_g ℋ_τ` on `L²(ℝ³)` (RC1 positive tail, PT3b)

arXiv 2612.17170v3, proof of `lem:moving-inverse`, instantiated with the frequency cuts
`ℒ_τ = lowCut τ R`, `ℋ_τ = highCut τ R` of `W12TailHS3D` and the unitary `𝒯₀ = opT0` of
`W12PartialInverseOps3D`.

* `opT0_mul_lowCut`: `𝒯₀ ℒ_τ = ℒ_τ 𝒯₀`. Both are Fourier multipliers: through the unitary `𝒜`,
  `𝒯₀` is multiplication by `-σ` and `ℒ_τ` by `1_{2π|ξ| ≤ Rτ}`.
* `adjoint_opT0L_mul`, `opT0L_mul_adjoint`: `𝒯₀` is unitary as an operator.
* `refOp hτ F R Tg = ℒ 𝒯₀ ℒ + ℋ T_g ℋ`, and `exists_refOp_inverse`: if `T_g` is coercive on high
  frequencies, `c ‖ℋ x‖² ≤ Re ⟪ℋ x, T_g ℋ x⟫` with `c > 0`, then `𝒮` has a two-sided inverse of
  norm `≤ max 1 c⁻¹`, and `‖𝒮‖ ≤ 1 + ‖T_g‖`.
* `exists_refOp_split`: Bessel (Hilbert–Schmidt) bounds `M₁, M₂, M₃` on `ℒ T_g ℋ`, `ℋ T_g ℒ`,
  `ℒ (T_g - 𝒯₀) ℒ` give `T_g - 𝒮 = N₁ + F₁` with `‖N₁‖ ≤ 3√δ`, rank `F₁ ≤ k`, `δ k ≤ ΣMᵢ`.

These are exactly the `S`, `Si`, `N₁`, `F₁` inputs of `PositiveTailInverse.exists_tail_inverse`.

## Status

PARTIAL (piece PT3b). Not yet done: the coercivity hypothesis for `T_g = opT` with the `W^{1,2}`
form (ellipticity, Young, `V ≥ 0`, `R ≥ R₀(1 + ‖G‖∞/τ)`) and the Bessel bounds of the three
pieces (local integrability of `|d_a|⁻¹`, likely from the body bounds of `W12ConvolutionFinal3D`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12ReferenceOp3D

open MeasureTheory Real FourierTransform ContinuousLinearMap RCLike
open scoped ENNReal _root_.InnerProductSpace

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.Scattering.W12TailHS3D
open MathlibExt.Analysis.InnerProductSpace.HSRankBound
open MathlibExt.Analysis.InnerProductSpace.PositiveTailInverse
open MathlibExt.Analysis.InnerProductSpace.ReferenceOperator

local notation "R3" => EuclideanSpace ℝ (Fin 3)

local notation "L2" => Lp ℂ 2 (volume : Measure R3)

variable {τ : ℝ}

/-- `𝒯₀` as a bounded operator of `L²`. -/
abbrev opT0L (hτ : τ ≠ 0) (F : HabFrame) : L2 →L[ℂ] L2 :=
  (opT0 hτ F).toLinearIsometry.toContinuousLinearMap

theorem adjoint_opT0L_mul (hτ : τ ≠ 0) (F : HabFrame) : adjoint (opT0L hτ F) * opT0L hτ F = 1 := by
  have h : adjoint (opT0L hτ F) = ((opT0 hτ F).symm : L2 →L[ℂ] L2) :=
    (opT0 hτ F).adjoint_eq_symm
  ext1 z
  rw [ContinuousLinearMap.mul_apply, h]
  simp

theorem opT0L_mul_adjoint (hτ : τ ≠ 0) (F : HabFrame) : opT0L hτ F * adjoint (opT0L hτ F) = 1 := by
  have h : adjoint (opT0L hτ F) = ((opT0 hτ F).symm : L2 →L[ℂ] L2) :=
    (opT0 hτ F).adjoint_eq_symm
  ext1 z
  rw [ContinuousLinearMap.mul_apply, h]
  simp

theorem coeFn_habPhaseDot (F : HabFrame) (g : HabXDotSp τ F) :
    (habPhaseDot τ F g : R3 → ℂ) =ᵐ[habMuDot τ F] fun ξ => habPhase τ F ξ * g ξ :=
  coeFn_habPhaseMul (measurable_habPhase τ F) (norm_habPhase τ F) g

/-- **`𝒯₀` commutes with `ℒ_τ`.** -/
theorem opT0_mul_lowCut (hτ : τ ≠ 0) (F : HabFrame) (R : ℝ) :
    opT0L hτ F * lowCut τ R = lowCut τ R * opT0L hτ F := by
  ext1 z
  change opT0 hτ F (lowCut τ R z) = lowCut τ R (opT0 hτ F z)
  apply (opA hτ F).injective
  rw [opA_opT0]
  apply Lp.ext
  have hac := habWMeasure_ac (habWDot τ F)
  have h7 := coeFn_opA hτ F (opT0 hτ F z)
  rw [opA_opT0] at h7
  filter_upwards [Lp.coeFn_neg (habPhaseDot τ F (opA hτ F (lowCut τ R z))),
    coeFn_habPhaseDot F (opA hτ F (lowCut τ R z)), coeFn_opA hτ F (lowCut τ R z),
    hac.ae_le (fourier_lowCut τ R z), coeFn_opA hτ F (lowCut τ R (opT0 hτ F z)),
    hac.ae_le (fourier_lowCut τ R (opT0 hτ F z)), h7,
    Lp.coeFn_neg (habPhaseDot τ F (opA hτ F z)), coeFn_habPhaseDot F (opA hτ F z),
    coeFn_opA hτ F z] with ξ e1 e2 ea eb ec ed ef1 ef2 ef3 eg
  rw [e1, Pi.neg_apply, e2]
  rw [ef2, Pi.neg_apply, ef3] at ef1
  linear_combination (-habPhase τ F ξ) * ea - ec
    - habPhase τ F ξ * wInvSqrt (habWDot τ F) ξ * eb - wInvSqrt (habWDot τ F) ξ * ed
    + lowIndFn τ R ξ * habPhase τ F ξ * eg + lowIndFn τ R ξ * ef1

/-- **The paper's reference operator** `𝒮 = ℒ_τ 𝒯₀ ℒ_τ + ℋ_τ T_g ℋ_τ`. -/
def refOp (hτ : τ ≠ 0) (F : HabFrame) (R : ℝ) (Tg : L2 →L[ℂ] L2) : L2 →L[ℂ] L2 :=
  lowCut τ R * opT0L hτ F * lowCut τ R + highCut τ R * Tg * highCut τ R

/-- **Lax–Milgram on high frequencies, unitarity on low frequencies** (`lem:moving-inverse`). -/
theorem exists_refOp_inverse (hτ : τ ≠ 0) (F : HabFrame) (R : ℝ) (Tg : L2 →L[ℂ] L2)
    {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ x, c * ‖highCut τ R x‖ ^ 2 ≤ re ⟪highCut τ R x, Tg (highCut τ R x)⟫_ℂ) :
    ∃ Si : L2 →L[ℂ] L2, refOp hτ F R Tg * Si = 1 ∧ Si * refOp hτ F R Tg = 1 ∧
      ‖Si‖ ≤ max 1 c⁻¹ ∧ ‖refOp hτ F R Tg‖ ≤ 1 + ‖Tg‖ :=
  exists_reference_inverse hc (lowCut_mul_self τ R) (lowCut_adjoint τ R)
    (lowCut_add_highCut τ R) (adjoint_opT0L_mul hτ F) (opT0L_mul_adjoint hτ F)
    (opT0_mul_lowCut hτ F R) hcoer

/-- **`T_g - 𝒮` is small plus finite rank** from Bessel bounds on its three pieces. -/
theorem exists_refOp_split (hτ : τ ≠ 0) (F : HabFrame) (R : ℝ) (Tg : L2 →L[ℂ] L2)
    {M₁ M₂ M₃ δ : ℝ} (hδ : 0 < δ)
    (h₁ : BesselBound (lowCut τ R * Tg * highCut τ R) M₁)
    (h₂ : BesselBound (highCut τ R * Tg * lowCut τ R) M₂)
    (h₃ : BesselBound (lowCut τ R * (Tg - opT0L hτ F) * lowCut τ R) M₃) :
    ∃ N₁ F₁ : L2 →L[ℂ] L2, ∃ k : ℕ, Tg - refOp hτ F R Tg = N₁ + F₁ ∧
      ‖N₁‖ ≤ 3 * Real.sqrt δ ∧ RankLe F₁ k ∧ δ * k ≤ M₁ + M₂ + M₃ :=
  exists_reference_split hδ (lowCut_add_highCut τ R) h₁ h₂ h₃

end MathlibExt.Analysis.Scattering.W12ReferenceOp3D
