/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12RefOpBound3D
public import MathlibExt.Analysis.Scattering.W12RefPiecesHS3D
import Mathlib

/-!
# The per-frame positive-tail inverse with b4 discharged (RC1, PT4a closed)

`exists_tail_inverse_W12_unif` took the three b4 Bessel bounds as hypotheses. Here they come from
`W12RefPiecesHS3D.besselBound_refPieces_lowQ` (b4, PR #1312), in its sharp form: the rank of the
correction `Fr` is `≤ k₁ + 4m` with

`δ k₁ ≤ 3 · refPiecesMOf Λ ζ̄ (lowQ hτ R P) r V_g G`,

where `lowQ hτ R P c` is the Hilbert–Schmidt square of the low factors `c Lφ 𝒜 ℒ`, `c Ldᵢ 𝒜 ℒ`.
This is the quantity whose `τ`- and direction-average b5 must show is `o(T)` (PT4_PLAN.md, GAP).

The realisation data are bundled as `PieceData τ F` (b4's structure).

Status: DONE (PT4a with b4 discharged; b5 open).
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12TailInverseLowQ3D

open MeasureTheory Real FourierTransform ContinuousLinearMap RCLike SchwartzMap LineDeriv
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate SchwartzMap

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.Scattering.W12TailHS3D
open MathlibExt.Analysis.Scattering.W12ReferenceOp3D
open MathlibExt.Analysis.Scattering.W12HighCoercive3D
open MathlibExt.Analysis.Scattering.W12RefOpBound3D
open MathlibExt.Analysis.Scattering.W12RefPiecesHS3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.W12ConvolutionFinal3D
open MathlibExt.Analysis.InnerProductSpace.HSRankBound
open MathlibExt.Analysis.InnerProductSpace.PositiveTailInverse

local notation "R3" => EuclideanSpace ℝ (Fin 3)

local notation "L2" => Lp ℂ 2 (volume : Measure R3)

variable {τ R : ℝ} {F : HabFrame}

set_option maxHeartbeats 800000 in
-- the statement carries the b3, b4 and tail hypotheses at once; elaboration needs the margin
/-- **PT4a, closed.** The per-`(T, τ, F)` positive-tail inverse with the b4 Bessel bounds
discharged: `M₁ = M₂ = M₃ = refPiecesMOf Λ ζ̄ (lowQ hτ R P) r V_g G`. -/
theorem exists_tail_inverse_lowQ (hτ : 0 < τ) (hR : 4 ≤ R) (P : PieceData τ F)
    (hη1 : ∀ x, |P.η x| ≤ 1)
    (ζ : Fin 3 → ℂ) (r Vg : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    {Λ ζb : ℝ} (hΛφ : ‖P.Lφ‖ ≤ Λ) (hΛd : ∀ i, ‖P.Ld i‖ ≤ Λ) (hζ : ∀ i, ‖ζ i‖ ≤ ζb)
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 2) (hr : ∀ᵐ x ∂volume, lam - 1 ≤ re (r x))
    (hRl : 8 ≤ lam * (R - 4)) (hK : 16 * coerK lam ζ r Vg G ≤ lam * (R * τ) ^ 2)
    {Vb : R3 → ℝ} (hVm : Measurable Vb) {Mb : ℝ} (hVM : ∀ x, Vb x ≤ Mb) (hV0 : ∀ x, 0 ≤ Vb x)
    (hVi : Integrable Vb)
    {C δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') (hC1 : max 1 (lam / 8)⁻¹ ≤ C)
    (hC2 : 2 + hiK (√2) (√2 / (R * τ)) ζ r Vg G ≤ C)
    (hsmall : C * (3 * √δ + (C + 1) * (2 * (√δ' + √(2 * Mb) / (R * τ)) +
      (√δ' + √(2 * Mb) / (R * τ)) ^ 2)) ≤ 1 / 2) :
    ∃ Fr W : L2 →L[ℂ] L2, ∃ k₁ m : ℕ,
      δ * k₁ ≤ 3 * refPiecesMOf Λ ζb (lowQ hτ R P) r Vg G ∧
      δ' * m ≤ τ * ballE R / (8 * π ^ 3) * ∫ x, Vb x ∧
      RankLe Fr (k₁ + 4 * m) ∧
      (opT hτ.ne' F (formR ζ r Vg G P.Lφ P.Ld) +
          tailU hτ.ne' F P.Lφ (sqrtCoef hVm hVM) ∘L
            adjoint (tailU hτ.ne' F P.Lφ (sqrtCoef hVm hVM)) - Fr) * W = 1 ∧
      W * (opT hτ.ne' F (formR ζ r Vg G P.Lφ P.Ld) +
          tailU hτ.ne' F P.Lφ (sqrtCoef hVm hVM) ∘L
            adjoint (tailU hτ.ne' F P.Lφ (sqrtCoef hVm hVM)) - Fr) = 1 ∧
      ‖W‖ ≤ 2 * C ∧ ‖W ∘L tailU hτ.ne' F P.Lφ (sqrtCoef hVm hVM)‖ ≤ 2 * C ∧
      ‖adjoint (tailU hτ.ne' F P.Lφ (sqrtCoef hVm hVM)) ∘L W‖ ≤ 2 * C ∧
      ‖adjoint (tailU hτ.ne' F P.Lφ (sqrtCoef hVm hVM)) ∘L W ∘L
        tailU hτ.ne' F P.Lφ (sqrtCoef hVm hVM)‖ ≤ 2 * C := by
  have hR0 : 0 ≤ R := by linarith
  have hb := besselBound_refPieces_lowQ (R := R) hτ hR0 P ζ r Vg G hΛφ hΛd hζ
  obtain ⟨h₁, hb⟩ := hb
  obtain ⟨h₂, h₃⟩ := hb
  have hI := exists_tail_inverse_W12_unif hτ hR P.hΦ P.hD P.hη P.hηc hη1 P.hLφ P.hLd ζ r Vg G
    hlam hlam1 hr hRl hK h₁ h₂ h₃ hVm hVM hV0 hVi hδ hδ' hC1 hC2 hsmall
  obtain ⟨Fr, hI⟩ := hI
  obtain ⟨W, hI⟩ := hI
  obtain ⟨k₁, hI⟩ := hI
  obtain ⟨m, hI⟩ := hI
  obtain ⟨hk, hI⟩ := hI
  have hk' : δ * k₁ ≤ 3 * refPiecesMOf Λ ζb (lowQ hτ R P) r Vg G := by
    have e : refPiecesMOf Λ ζb (lowQ hτ R P) r Vg G + refPiecesMOf Λ ζb (lowQ hτ R P) r Vg G +
        refPiecesMOf Λ ζb (lowQ hτ R P) r Vg G = 3 * refPiecesMOf Λ ζb (lowQ hτ R P) r Vg G := by
      ring
    exact e ▸ hk
  exact ⟨Fr, W, k₁, m, hk', hI⟩

end MathlibExt.Analysis.Scattering.W12TailInverseLowQ3D
