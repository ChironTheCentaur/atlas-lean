/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12PairingIdentity3D
public import MathlibExt.Analysis.Scattering.W12RefOpBound3D
public import MathlibExt.Analysis.Scattering.W12RefPiecesHS3D
import Mathlib

/-!
# The compressed identity with the positive-tail inverses (RC1, PT4c)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, proof of Lemma 3.2 (`lem:step7c-w12`). For each
`τ > 0` and frame `F`, the two media get the positive-tail inverses of PT4a
(`W12RefOpBound3D.exists_tail_inverse_W12_unif`): with `V = V_g + V_t`, `V_t = V_b ≥ 0`,

`(𝒯(V) − 𝓕ᵢ) Wᵢ = 1 = Wᵢ (𝒯(V) − 𝓕ᵢ)`, `rank 𝓕ᵢ ≤ k_i + 4 m_i`, `‖Wᵢ‖ ≤ 2C`,

and `W12PairingIdentity3D.compression_eq_W12` then gives `P Q P = P (N₁ − N₂) P` on the
compatible weights, `Nᵢ = respOp Wᵢ Cᵢ⁺ Cᵢ⁻`.

## η bridge

`compression_eq_W12` takes a complex continuous cut-off `η`; b3/b4 (`PieceData`) take a real
smooth one. Here `η = ηC P := (P.η · : ℂ)`, and the hypothesis `conj η · η = 1` off the coefficient
support is derived from `P.η x ^ 2 = 1` (`hηr_of_sq`). The consumer of PT4 (the `W12TraceDecay`
assembly) must use a cut-off of this form.

## Named inputs

The three low-piece Bessel bounds of each medium (`h₁₁ h₁₂ h₁₃`, `h₂₁ h₂₂ h₂₃`) are hypotheses
with free `M`: b5 (thread "Finish tube estimate", `pt/B5_PLAN.md`) will supply them at
`M = lowPiecesM R τ r V_g G`; b4's `besselBound_refPieces_lowQ` already supplies them at
`M = refPiecesMOf …`.

Status: DONE (PT4c).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12CompressionW12Inst3D

open MeasureTheory Real FourierTransform ContinuousLinearMap RCLike SchwartzMap LineDeriv
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate SchwartzMap

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.BoxCutoffMul3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.HabermanW13DtNLink3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.W12MollifiedIdentity3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12PairingOps3D
open MathlibExt.Analysis.Scattering.W12PairingIdentity3D
open MathlibExt.Analysis.Scattering.W12CompressionAlgebra
open MathlibExt.Analysis.Scattering.W12TailHS3D
open MathlibExt.Analysis.Scattering.W12ReferenceOp3D
open MathlibExt.Analysis.Scattering.W12HighCoercive3D
open MathlibExt.Analysis.Scattering.W12TailInverse3D
open MathlibExt.Analysis.Scattering.W12RefOpBound3D
open MathlibExt.Analysis.Scattering.W12RefPiecesHS3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.W12ConvolutionFinal3D
open MathlibExt.Analysis.InnerProductSpace.HSRankBound
open MathlibExt.Analysis.InnerProductSpace.PositiveTailInverse
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.HabermanBrownDataLink3D
open MathlibExt.Analysis.Scattering.W12RealiseSol3D
open MathlibExt.Analysis.Scattering.W12BoxConjSol3D
open MathlibExt.Analysis.Scattering.W12ConjSolBox3D
open MathlibExt.Analysis.Scattering.W12ComplexPairing3D
open MathlibExt.Analysis.Scattering.W12AdjointFrame3D
open MathlibExt.Analysis.Scattering.W12PairingExpand3D
open MathlibExt.Analysis.Scattering.W12PairingTerms3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

local notation "L2" => Lp ℂ 2 (volume : Measure R3)

variable {τ R : ℝ} {F : HabFrame}

/-! ## Section 1: the η bridge -/

/-- The complex cut-off of a `PieceData`: `ηC P x = (P.η x : ℂ)`. -/
def ηC (P : PieceData τ F) : R3 → ℂ := fun x => (P.η x : ℂ)

theorem continuous_ηC (P : PieceData τ F) : Continuous (ηC P) :=
  Complex.continuous_ofReal.comp P.hη.continuous

theorem hasCompactSupport_ηC (P : PieceData τ F) : HasCompactSupport (ηC P) :=
  P.hηc.comp_left Complex.ofReal_zero

theorem hLφ_ηC (P : PieceData τ F) :
    ∀ ψ, (P.Lφ ψ : R3 → ℂ) =ᵐ[volume] fun x => ηC P x * P.Φ ψ x :=
  P.hLφ

theorem hLd_ηC (P : PieceData τ F) :
    ∀ m ψ, (P.Ld m ψ : R3 → ℂ) =ᵐ[volume] fun x => ηC P x * P.DΦ (unitE m) ψ x :=
  P.hLd

/-- `conj η · η = 1` where the real cut-off squares to `1`. -/
theorem conj_ηC_mul_self (P : PieceData τ F) {x : R3} (h : P.η x ^ 2 = 1) :
    conj (ηC P x) * ηC P x = 1 := by
  simp only [ηC, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, ← sq, h, Complex.ofReal_one]

/-- The `hηr` hypothesis of `compression_eq_W12` from its real form. -/
theorem hηr_of_sq (P : PieceData τ F) {r V : Lp ℂ ∞ (volume : Measure R3)}
    {G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)}
    (h : ∀ᵐ x ∂(volume : Measure R3), P.η x ^ 2 = 1 ∨ (r x = 0 ∧ V x = 0 ∧ ∀ m, G m x = 0)) :
    ∀ᵐ x ∂(volume : Measure R3),
      conj (ηC P x) * ηC P x = 1 ∨ (r x = 0 ∧ V x = 0 ∧ ∀ m, G m x = 0) := by
  filter_upwards [h] with x hx
  rcases hx with hx | hx
  · exact Or.inl (conj_ηC_mul_self P hx)
  · exact Or.inr hx

/-! ## Section 2: the tail inverse in the form `compression_eq_W12` takes -/

/-- A right inverse of `𝒯(V_g) + 𝒰𝒰† − 𝓕` is a right inverse of `𝒯(V_g + V_t) − 𝓕`. -/
theorem right_inv_add_tail (hτ : τ ≠ 0) (ζ : Fin 3 → ℂ) (r Vg Vt : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) (Lφ : HabXDotSp τ F →L[ℂ] L2)
    (Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2) {Vb : R3 → ℝ} (hVm : Measurable Vb) {Mb : ℝ}
    (hVM : ∀ x, Vb x ≤ Mb) (hV0 : ∀ x, 0 ≤ Vb x)
    (hVt : (Vt : R3 → ℂ) =ᵐ[volume] fun x => (Vb x : ℂ)) {Fr W : L2 →L[ℂ] L2}
    (h : (opT hτ F (formR ζ r Vg G Lφ Ld) +
        tailU hτ F Lφ (sqrtCoef hVm hVM) ∘L adjoint (tailU hτ F Lφ (sqrtCoef hVm hVM)) - Fr) * W
      = 1) :
    (opT hτ F (formR ζ r (Vg + Vt) G Lφ Ld) - Fr) ∘L W = 1 := by
  rw [opT_formR_add_tail hτ ζ r Vg Vt G Lφ Ld hVm hVM hV0 hVt]
  exact h

/-- A left inverse of `𝒯(V_g) + 𝒰𝒰† − 𝓕` is a left inverse of `𝒯(V_g + V_t) − 𝓕`. -/
theorem left_inv_add_tail (hτ : τ ≠ 0) (ζ : Fin 3 → ℂ) (r Vg Vt : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) (Lφ : HabXDotSp τ F →L[ℂ] L2)
    (Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2) {Vb : R3 → ℝ} (hVm : Measurable Vb) {Mb : ℝ}
    (hVM : ∀ x, Vb x ≤ Mb) (hV0 : ∀ x, 0 ≤ Vb x)
    (hVt : (Vt : R3 → ℂ) =ᵐ[volume] fun x => (Vb x : ℂ)) {Fr W : L2 →L[ℂ] L2}
    (h : W * (opT hτ F (formR ζ r Vg G Lφ Ld) +
        tailU hτ F Lφ (sqrtCoef hVm hVM) ∘L adjoint (tailU hτ F Lφ (sqrtCoef hVm hVM)) - Fr)
      = 1) :
    W ∘L (opT hτ F (formR ζ r (Vg + Vt) G Lφ Ld) - Fr) = 1 := by
  rw [opT_formR_add_tail hτ ζ r Vg Vt G Lφ Ld hVm hVM hV0 hVt]
  exact h

/-! ## Section 3: PT4c -/

/-- The per-medium package of PT4a, for `V = V_g + V_t`: a finite-rank `Fr` and a two-sided
inverse `W` of `𝒯(V) − Fr`, with the rank count and the norm bounds. -/
def TailPackage (hτ : 0 < τ) (R : ℝ) (P : PieceData τ F) (r Vg Vt : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) {Vb : R3 → ℝ} (hVm : Measurable Vb) {Mb : ℝ}
    (hVM : ∀ x, Vb x ≤ Mb) (δ δ' C Mlow : ℝ) (Fr W : L2 →L[ℂ] L2) : Prop :=
  ∃ k m : ℕ, δ * k ≤ Mlow ∧ δ' * m ≤ τ * ballE R / (8 * π ^ 3) * ∫ x, Vb x ∧
    RankLe Fr (k + 4 * m) ∧
    (opT hτ.ne' F (formR (habZeta τ F) r (Vg + Vt) G P.Lφ P.Ld) - Fr) ∘L W = 1 ∧
    W ∘L (opT hτ.ne' F (formR (habZeta τ F) r (Vg + Vt) G P.Lφ P.Ld) - Fr) = 1 ∧
    ‖W‖ ≤ 2 * C ∧ ‖W ∘L tailU hτ.ne' F P.Lφ (sqrtCoef hVm hVM)‖ ≤ 2 * C ∧
    ‖adjoint (tailU hτ.ne' F P.Lφ (sqrtCoef hVm hVM)) ∘L W‖ ≤ 2 * C ∧
    ‖adjoint (tailU hτ.ne' F P.Lφ (sqrtCoef hVm hVM)) ∘L W ∘L
      tailU hτ.ne' F P.Lφ (sqrtCoef hVm hVM)‖ ≤ 2 * C

set_option maxHeartbeats 800000 in
-- the statement carries the b3, b5 and tail hypotheses at once; elaboration needs the margin
/-- **PT4a in the `V = V_g + V_t` form**: the tail package exists, from the three low-piece
Bessel bounds (b5, named hypotheses) and the b3 coercivity hypotheses. -/
theorem exists_tailPackage (hτ : 0 < τ) (hR : 4 ≤ R) (P : PieceData τ F)
    (hη1 : ∀ x, |P.η x| ≤ 1) (r Vg Vt : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 2) (hr : ∀ᵐ x ∂volume, lam - 1 ≤ re (r x))
    (hRl : 8 ≤ lam * (R - 4)) (hK : 16 * coerK lam (habZeta τ F) r Vg G ≤ lam * (R * τ) ^ 2)
    {M₁ M₂ M₃ : ℝ}
    (h₁ : BesselBound (lowCut τ R *
      opT hτ.ne' F (formR (habZeta τ F) r Vg G P.Lφ P.Ld) * highCut τ R) M₁)
    (h₂ : BesselBound (highCut τ R *
      opT hτ.ne' F (formR (habZeta τ F) r Vg G P.Lφ P.Ld) * lowCut τ R) M₂)
    (h₃ : BesselBound (lowCut τ R * (opT hτ.ne' F (formR (habZeta τ F) r Vg G P.Lφ P.Ld) -
      opT0L hτ.ne' F) * lowCut τ R) M₃)
    {Vb : R3 → ℝ} (hVm : Measurable Vb) {Mb : ℝ} (hVM : ∀ x, Vb x ≤ Mb) (hV0 : ∀ x, 0 ≤ Vb x)
    (hVi : Integrable Vb) (hVt : (Vt : R3 → ℂ) =ᵐ[volume] fun x => (Vb x : ℂ))
    {C δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') (hC1 : max 1 (lam / 8)⁻¹ ≤ C)
    (hC2 : 2 + hiK (√2) (√2 / (R * τ)) (habZeta τ F) r Vg G ≤ C)
    (hsmall : C * (3 * √δ + (C + 1) * (2 * (√δ' + √(2 * Mb) / (R * τ)) +
      (√δ' + √(2 * Mb) / (R * τ)) ^ 2)) ≤ 1 / 2) :
    ∃ Fr W : L2 →L[ℂ] L2,
      TailPackage hτ R P r Vg Vt G hVm hVM δ δ' C (M₁ + M₂ + M₃) Fr W := by
  have hI := exists_tail_inverse_W12_unif hτ hR P.hΦ P.hD P.hη P.hηc hη1 P.hLφ P.hLd
    (habZeta τ F) r Vg G hlam hlam1 hr hRl hK h₁ h₂ h₃ hVm hVM hV0 hVi hδ hδ' hC1 hC2 hsmall
  obtain ⟨Fr, W, k, m, hk, hm, hrk, hR', hL', hW, hWU, hUW, hUWU⟩ := hI
  exact ⟨Fr, W, k, m, hk, hm, hrk,
    right_inv_add_tail hτ.ne' _ r Vg Vt G P.Lφ P.Ld hVm hVM hV0 hVt hR',
    left_inv_add_tail hτ.ne' _ r Vg Vt G P.Lφ P.Ld hVm hVM hV0 hVt hL', hW, hWU, hUW, hUWU⟩

set_option maxHeartbeats 1000000 in
-- `compression_eq_W12` carries the full conductivity data of both media
/-- **PT4c.** For `τ > 0`, frame `F` and the two media with `Vᵢ = V_{g,i} + V_{t,i}`: any tail
packages `(𝓕ᵢ, Wᵢ)` (from `exists_tailPackage`) satisfy the compressed identity
`P Q P = P (N₁ − N₂) P` on the compatible weights, with the complex cut-off `ηC P`. -/
theorem compression_of_tailPackage (hτ : 0 < τ) (P : PieceData τ F)
    (hR6 : HabRealise6 τ F P.Φ P.DΦ) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0)
    {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) {γ₁ γ₂ χ₁ χ₂ : R3 → ℝ} {N₁ N₂ : ℝ}
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁)}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂)}
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂)
    (hγ₁ : AEStronglyMeasurable γ₁ volume) (hγ₂ : AEStronglyMeasurable γ₂ volume)
    {Cγ₁ Cγ₂ : ℝ} (hCγ₁ : ∀ x, |γ₁ x| ≤ Cγ₁) (hCγ₂ : ∀ x, |γ₂ x| ≤ Cγ₂)
    (hχ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₁) (hχ₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₂)
    (hne₁ : ∀ x, χ₁ x ≠ 0) (hne₂ : ∀ x, χ₂ x ≠ 0) (hc₁ : IsCut χ₁ N₁) (hc₂ : IsCut χ₂ N₂)
    (hb : VanishesBoxBdryR L (fun y => χ₁ y - χ₂ y))
    (hout : ∀ x ∉ boxSetND b3 L, coefR γ₁ χ₁ x = coefR γ₂ χ₂ x ∧
      coefV γ₁ χ₁ x = coefV γ₂ χ₂ x ∧ ∀ m, coefG γ₁ χ₁ m x = coefG γ₂ χ₂ m x)
    (r₁ Vg₁ Vt₁ r₂ Vg₂ Vt₂ : Lp ℂ ∞ (volume : Measure R3))
    (G₁ G₂ : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    (hcoef₁ : ∀ᵐ x ∂(volume : Measure R3), r₁ x = coefR γ₁ χ₁ x ∧
      (Vg₁ + Vt₁) x = coefV γ₁ χ₁ x ∧ ∀ m, G₁ m x = coefG γ₁ χ₁ m x)
    (hcoef₂ : ∀ᵐ x ∂(volume : Measure R3), r₂ x = coefR γ₂ χ₂ x ∧
      (Vg₂ + Vt₂) x = coefV γ₂ χ₂ x ∧ ∀ m, G₂ m x = coefG γ₂ χ₂ m x)
    (hηr₁ : ∀ᵐ x ∂(volume : Measure R3),
      P.η x ^ 2 = 1 ∨ (r₁ x = 0 ∧ (Vg₁ + Vt₁) x = 0 ∧ ∀ m, G₁ m x = 0))
    (hηr₂ : ∀ᵐ x ∂(volume : Measure R3),
      P.η x ^ 2 = 1 ∨ (r₂ x = 0 ∧ (Vg₂ + Vt₂) x = 0 ∧ ∀ m, G₂ m x = 0))
    {F₁ F₂ W₁ W₂ : L2 →L[ℂ] L2}
    (hW₁ : (opT hτ.ne' F (formR (habZeta τ F) r₁ (Vg₁ + Vt₁) G₁ P.Lφ P.Ld) - F₁) ∘L W₁ = 1)
    (hW₂ : W₂ ∘L (opT hτ.ne' F (formR (habZeta τ F) r₂ (Vg₂ + Vt₂) G₂ P.Lφ P.Ld) - F₂) = 1) :
    (compat F₁ F₂ W₁ W₂
        (srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld r₁
          (Vg₁ + Vt₁) G₁)
        (srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld r₂
          (Vg₂ + Vt₂) G₂)).starProjection ∘L
      (freeQ (τ := τ) F (continuous_ηC P) (hasCompactSupport_ηC P) he3 r₁ (Vg₁ + Vt₁) G₁ -
        freeQ (τ := τ) F (continuous_ηC P) (hasCompactSupport_ηC P) he3 r₂ (Vg₂ + Vt₂) G₂) ∘L
      (compat F₁ F₂ W₁ W₂
        (srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld r₁
          (Vg₁ + Vt₁) G₁)
        (srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld r₂
          (Vg₂ + Vt₂) G₂)).starProjection =
    (compat F₁ F₂ W₁ W₂
        (srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld r₁
          (Vg₁ + Vt₁) G₁)
        (srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld r₂
          (Vg₂ + Vt₂) G₂)).starProjection ∘L
      (respOp W₁
          (srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld r₁
            (Vg₁ + Vt₁) G₁)
          (srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld r₁
            (Vg₁ + Vt₁) G₁) -
        respOp W₂
          (srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld r₂
            (Vg₂ + Vt₂) G₂)
          (srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld r₂
            (Vg₂ + Vt₂) G₂)) ∘L
      (compat F₁ F₂ W₁ W₂
        (srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld r₁
          (Vg₁ + Vt₁) G₁)
        (srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld r₂
          (Vg₂ + Vt₂) G₂)).starProjection :=
  compression_eq_W12 hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 hR6 (hLφ_ηC P)
    (hLd_ηC P) h13 h23 hL hc_min hdtn hγ₁ hγ₂ hCγ₁ hCγ₂ hχ₁ hχ₂ hne₁ hne₂ hc₁ hc₂ hb hout
    r₁ (Vg₁ + Vt₁) r₂ (Vg₂ + Vt₂) G₁ G₂ hcoef₁ hcoef₂ (hηr_of_sq P hηr₁) (hηr_of_sq P hηr₂) hW₁ hW₂

/-- The two inverse equations `compression_eq_W12` needs, read off two tail packages: the right
inverse of medium 1 and the left inverse of medium 2. -/
theorem inverses_of_tailPackage (hτ : 0 < τ) (P : PieceData τ F)
    (r₁ Vg₁ Vt₁ r₂ Vg₂ Vt₂ : Lp ℂ ∞ (volume : Measure R3))
    (G₁ G₂ : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    {Fr₁ W₁ Fr₂ W₂ : L2 →L[ℂ] L2} {Vb₁ Vb₂ : R3 → ℝ} {hVm₁ : Measurable Vb₁}
    {hVm₂ : Measurable Vb₂} {Mb : ℝ} {hVM₁ : ∀ x, Vb₁ x ≤ Mb} {hVM₂ : ∀ x, Vb₂ x ≤ Mb}
    {C δ δ' Mlow₁ Mlow₂ : ℝ}
    (hP₁ : TailPackage hτ R P r₁ Vg₁ Vt₁ G₁ hVm₁ hVM₁ δ δ' C Mlow₁ Fr₁ W₁)
    (hP₂ : TailPackage hτ R P r₂ Vg₂ Vt₂ G₂ hVm₂ hVM₂ δ δ' C Mlow₂ Fr₂ W₂) :
    (opT hτ.ne' F (formR (habZeta τ F) r₁ (Vg₁ + Vt₁) G₁ P.Lφ P.Ld) - Fr₁) ∘L W₁ = 1 ∧
      W₂ ∘L (opT hτ.ne' F (formR (habZeta τ F) r₂ (Vg₂ + Vt₂) G₂ P.Lφ P.Ld) - Fr₂) = 1 := by
  obtain ⟨_, _, _, _, _, h₁, _⟩ := hP₁
  obtain ⟨_, _, _, _, _, _, h₂, _⟩ := hP₂
  exact ⟨h₁, h₂⟩

end MathlibExt.Analysis.Scattering.W12CompressionW12Inst3D
