/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12CompressionW12Inst3D
public import MathlibExt.Analysis.Scattering.W12FrameBound3D
public import MathlibExt.Analysis.Scattering.W12RotationRecover3D

/-!
# The per-frame trace bound for the mollified response (RC1, PT4f-2b)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, proof of Lemma 3.2 (`lem:step7c-w12`), for one `T`,
one `τ` and one frame `(F, e₃)`.

* `exists_pieceData`: for `τ ≥ 1` and a real smooth compactly supported cut-off `η₀`, b3/b4's
  realisation bundle `PieceData τ F` with `P.η = η₀` (from `exists_habRealise6` and
  `exists_realiseMaps`), so that the complex cut-off `ηC P` is `(η₀ · : ℂ)`.
* `trNormQT_le_of_packages`: the trace norm `trNormQT` of the mollified response `Q_T`
  (`W12RotationRecover3D`) at the cut-off `ηC P`, for two tail packages
  (`W12CompressionW12Inst3D.TailPackage`, PT4a) at the splits `V_T = V_{g,i} + (V_T − V_{g,i})`,
  the four source Bessel bounds and a split `Q_T = Q_A + Q_B`, is at most
  `2C √M₁⁻ √M₁⁺ + 2C √M₂⁻ √M₂⁺ + 2 √K √M_A + ‖Q_B‖₁ + ‖P Q_B P‖₁` with the explicit rank bound
  `K = (Mlow₁ + Mlow₂)/δ + 4 (τ ballE R/(8π³)) (∫V_{b,1} + ∫V_{b,2})/δ'`.

The hypotheses of the compressed identity (`compression_of_tailPackage`: equal DtN data, cut
properties of `χ_T`, coefficients equal off the box, `η₀² = 1` on their support) are carried
as hypotheses; PT4f-5 discharges them for `HabConductivityW12` data.

Status: DONE (PT4f-2b).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12FrameInstance3D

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
open MathlibExt.Analysis.Scattering.W12PairingExpand3D
open MathlibExt.Analysis.Scattering.W12CompressionAlgebra
open MathlibExt.Analysis.Scattering.W12TailHS3D
open MathlibExt.Analysis.Scattering.W12RefPiecesHS3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.InnerProductSpace.HSRankBound
open MathlibExt.Analysis.InnerProductSpace.PositiveTailInverse
open MathlibExt.Analysis.Scattering.W12TraceIdentity3D
open MathlibExt.Analysis.Scattering.W12TraceSplit3D
open MathlibExt.Analysis.Scattering.W12MollifiedFamily3D
open MathlibExt.Analysis.Scattering.W12RotationRecover3D
open MathlibExt.Analysis.Scattering.W12CompressionW12Inst3D
open MathlibExt.Analysis.Scattering.W12FrameBound3D
open MathlibExt.Analysis.Scattering.W12CompressedTrace3D
open MathlibExt.Analysis.Scattering.W12ConvolutionFinal3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

local notation "L2" => Lp ℂ 2 (volume : Measure R3)

/-! ## Section 1: the realisation bundle with a prescribed cut-off -/

/-- **b3/b4's `PieceData` with a prescribed real cut-off** `η₀` (`τ ≥ 1`), together with the full
`HabRealise6` bundle of its realisation maps. -/
theorem exists_pieceData {τ : ℝ} (hτ : 1 ≤ τ) (F : HabFrame) {η₀ : R3 → ℝ}
    (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η₀) (hηc : HasCompactSupport η₀) :
    ∃ P : PieceData τ F, P.η = η₀ ∧ HabRealise6 τ F P.Φ P.DΦ := by
  obtain ⟨Φ, DΦ, hR⟩ := exists_habRealise6 hτ F
  have hc : Continuous fun x => (η₀ x : ℂ) := Complex.continuous_ofReal.comp hη.continuous
  have hcc : HasCompactSupport fun x => (η₀ x : ℂ) := hηc.comp_left Complex.ofReal_zero
  obtain ⟨Lφ, Ld, hLφ, hLd⟩ := exists_realiseMaps hR hc hcc fun m => unitE m
  exact ⟨⟨Φ, DΦ, hR.1, hR.2.1, η₀, hη, hηc, Lφ, Ld, hLφ, fun i ψ => hLd i ψ⟩, rfl, hR⟩

/-! ## Section 2: the per-frame bound -/

variable {τ R : ℝ} {F : HabFrame}

/-- The rank count of a tail package, as a real bound: `k + 4m ≤ Mlow/δ + 4 c ∫V_b / δ'`. -/
theorem rank_le_of_tailPackage {δ δ' Mlow c : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') {Vb : R3 → ℝ}
    {k m : ℕ} (hk : δ * k ≤ Mlow) (hm : δ' * m ≤ c * ∫ x, Vb x) :
    ((k + 4 * m : ℕ) : ℝ) ≤ Mlow / δ + 4 * (c * ∫ x, Vb x) / δ' := by
  have h1 : (k : ℝ) ≤ Mlow / δ := by rw [le_div_iff₀ hδ, mul_comm]; exact hk
  have h2 : (m : ℝ) ≤ (c * ∫ x, Vb x) / δ' := by rw [le_div_iff₀ hδ', mul_comm]; exact hm
  push_cast
  have : 4 * (c * ∫ x, Vb x) / δ' = 4 * ((c * ∫ x, Vb x) / δ') := by ring
  rw [this]
  linarith

set_option maxHeartbeats 1600000 in
-- carries the full data of both media, two tail packages and the four source bounds
/-- **PT4f-2b, the per-frame bound for the mollified response.** For `τ > 0`, a frame with unit
`e₃ ⊥ F.e₁, F.e₂`, the cut-off `ηC P`, two tail packages `(Frᵢ, Wᵢ)` of the media
`γᵢ = e^{2hᵢ}`, `χᵢ = χ_T(hᵢ)` at `V_T = V_{g,i} + (V_T − V_{g,i})`, Bessel bounds of the four
sources and a split `Q_T = Q_A + Q_B` with `Q_A` Hilbert–Schmidt:
`‖Q_T‖₁ ≤ 2C √M₁⁻ √M₁⁺ + 2C √M₂⁻ √M₂⁺ + 2 √K √M_A + ‖Q_B‖₁ + ‖P Q_B P‖₁`. -/
theorem trNormQT_le_of_packages (T : ℝ) (hτ : 0 < τ) (P : PieceData τ F)
    (hR6 : HabRealise6 τ F P.Φ P.DΦ) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0) {h₁ h₂ : R3 → ℝ}
    {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) {N₁ N₂ : ℝ}
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 (expW h₁))}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 (expW h₂))}
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂)
    (hγ₁ : AEStronglyMeasurable (expW h₁) volume) (hγ₂ : AEStronglyMeasurable (expW h₂) volume)
    {Cγ₁ Cγ₂ : ℝ} (hCγ₁ : ∀ x, |expW h₁ x| ≤ Cγ₁) (hCγ₂ : ∀ x, |expW h₂ x| ≤ Cγ₂)
    (hχ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (molChi T h₁))
    (hχ₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (molChi T h₂))
    (hne₁ : ∀ x, molChi T h₁ x ≠ 0) (hne₂ : ∀ x, molChi T h₂ x ≠ 0)
    (hc₁ : IsCut (molChi T h₁) N₁) (hc₂ : IsCut (molChi T h₂) N₂)
    (hb : VanishesBoxBdryR L (fun y => molChi T h₁ y - molChi T h₂ y))
    (hout : ∀ x ∉ boxSetND b3 L,
      coefR (expW h₁) (molChi T h₁) x = coefR (expW h₂) (molChi T h₂) x ∧
      coefV (expW h₁) (molChi T h₁) x = coefV (expW h₂) (molChi T h₂) x ∧
      ∀ m, coefG (expW h₁) (molChi T h₁) m x = coefG (expW h₂) (molChi T h₂) m x)
    (hcoef₁ : ∀ᵐ x ∂(volume : Measure R3),
      molR T (expW h₁) h₁ x = coefR (expW h₁) (molChi T h₁) x ∧
      molV T (expW h₁) h₁ x = coefV (expW h₁) (molChi T h₁) x ∧
      ∀ m, molG T (expW h₁) h₁ m x = coefG (expW h₁) (molChi T h₁) m x)
    (hcoef₂ : ∀ᵐ x ∂(volume : Measure R3),
      molR T (expW h₂) h₂ x = coefR (expW h₂) (molChi T h₂) x ∧
      molV T (expW h₂) h₂ x = coefV (expW h₂) (molChi T h₂) x ∧
      ∀ m, molG T (expW h₂) h₂ m x = coefG (expW h₂) (molChi T h₂) m x)
    (hηr₁ : ∀ᵐ x ∂(volume : Measure R3), P.η x ^ 2 = 1 ∨ (molR T (expW h₁) h₁ x = 0 ∧
      molV T (expW h₁) h₁ x = 0 ∧ ∀ m, molG T (expW h₁) h₁ m x = 0))
    (hηr₂ : ∀ᵐ x ∂(volume : Measure R3), P.η x ^ 2 = 1 ∨ (molR T (expW h₂) h₂ x = 0 ∧
      molV T (expW h₂) h₂ x = 0 ∧ ∀ m, molG T (expW h₂) h₂ m x = 0))
    (Vg₁ Vg₂ : Lp ℂ ∞ (volume : Measure R3))
    {Fr₁ W₁ Fr₂ W₂ : L2 →L[ℂ] L2} {Vb₁ Vb₂ : R3 → ℝ} {hVm₁ : Measurable Vb₁}
    {hVm₂ : Measurable Vb₂} {Mb : ℝ} {hVM₁ : ∀ x, Vb₁ x ≤ Mb} {hVM₂ : ∀ x, Vb₂ x ≤ Mb}
    {C δ δ' Mlow₁ Mlow₂ : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ')
    (hP₁ : TailPackage hτ R P (molR T (expW h₁) h₁) Vg₁ (molV T (expW h₁) h₁ - Vg₁)
      (molG T (expW h₁) h₁) hVm₁ hVM₁ δ δ' C Mlow₁ Fr₁ W₁)
    (hP₂ : TailPackage hτ R P (molR T (expW h₂) h₂) Vg₂ (molV T (expW h₂) h₂ - Vg₂)
      (molG T (expW h₂) h₂) hVm₂ hVM₂ δ δ' C Mlow₂ Fr₂ W₂)
    {M₁p M₁m M₂p M₂m : ℝ}
    (h₁p : BesselBound (srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
      (molR T (expW h₁) h₁) (molV T (expW h₁) h₁) (molG T (expW h₁) h₁)) M₁p)
    (h₁m : BesselBound (srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
      (molR T (expW h₁) h₁) (molV T (expW h₁) h₁) (molG T (expW h₁) h₁)) M₁m)
    (h₂p : BesselBound (srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
      (molR T (expW h₂) h₂) (molV T (expW h₂) h₂) (molG T (expW h₂) h₂)) M₂p)
    (h₂m : BesselBound (srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
      (molR T (expW h₂) h₂) (molV T (expW h₂) h₂) (molG T (expW h₂) h₂)) M₂m)
    {QA QB : Weights →L[ℂ] Weights}
    (hsplit : QT (continuous_ηC P) (hasCompactSupport_ηC P) h₁ h₂ T τ F he3 = QA + QB)
    {MA : ℝ} (hA : BesselBound QA MA) (hB : TrSummable wBasis QB)
    (hPB : TrSummable wBasis
      ((compat Fr₁ Fr₂ W₁ W₂
        (srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
          (molR T (expW h₁) h₁) (molV T (expW h₁) h₁) (molG T (expW h₁) h₁))
        (srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
          (molR T (expW h₂) h₂) (molV T (expW h₂) h₂) (molG T (expW h₂) h₂))).starProjection ∘L
        QB ∘L
      (compat Fr₁ Fr₂ W₁ W₂
        (srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
          (molR T (expW h₁) h₁) (molV T (expW h₁) h₁) (molG T (expW h₁) h₁))
        (srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
          (molR T (expW h₂) h₂) (molV T (expW h₂) h₂) (molG T (expW h₂) h₂))).starProjection)) :
    trNormQT (continuous_ηC P) (hasCompactSupport_ηC P) h₁ h₂ T τ F e3 ≤
      ENNReal.ofReal (2 * C * (√M₁m * √M₁p)) + ENNReal.ofReal (2 * C * (√M₂m * √M₂p)) +
      ENNReal.ofReal (2 * (√((Mlow₁ + Mlow₂) / δ +
        4 * (τ * ballE R / (8 * π ^ 3) * ((∫ x, Vb₁ x) + ∫ x, Vb₂ x)) / δ') * √MA)) +
      trNormW QB +
      trNormW ((compat Fr₁ Fr₂ W₁ W₂
        (srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
          (molR T (expW h₁) h₁) (molV T (expW h₁) h₁) (molG T (expW h₁) h₁))
        (srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
          (molR T (expW h₂) h₂) (molV T (expW h₂) h₂) (molG T (expW h₂) h₂))).starProjection ∘L
        QB ∘L
      (compat Fr₁ Fr₂ W₁ W₂
        (srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
          (molR T (expW h₁) h₁) (molV T (expW h₁) h₁) (molG T (expW h₁) h₁))
        (srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
          (molR T (expW h₂) h₂) (molV T (expW h₂) h₂) (molG T (expW h₂) h₂))).starProjection) := by
  have hadd₁ : Vg₁ + (molV T (expW h₁) h₁ - Vg₁) = molV T (expW h₁) h₁ := add_sub_cancel _ _
  have hadd₂ : Vg₂ + (molV T (expW h₂) h₂ - Vg₂) = molV T (expW h₂) h₂ := add_sub_cancel _ _
  obtain ⟨hW₁, hW₂⟩ := inverses_of_tailPackage hτ P _ _ _ _ _ _ _ _ hP₁ hP₂
  have hcoef₁' : ∀ᵐ x ∂(volume : Measure R3), molR T (expW h₁) h₁ x = coefR (expW h₁)
      (molChi T h₁) x ∧ (Vg₁ + (molV T (expW h₁) h₁ - Vg₁)) x = coefV (expW h₁) (molChi T h₁) x ∧
      ∀ m, molG T (expW h₁) h₁ m x = coefG (expW h₁) (molChi T h₁) m x := by
    rw [hadd₁]; exact hcoef₁
  have hcoef₂' : ∀ᵐ x ∂(volume : Measure R3), molR T (expW h₂) h₂ x = coefR (expW h₂)
      (molChi T h₂) x ∧ (Vg₂ + (molV T (expW h₂) h₂ - Vg₂)) x = coefV (expW h₂) (molChi T h₂) x ∧
      ∀ m, molG T (expW h₂) h₂ m x = coefG (expW h₂) (molChi T h₂) m x := by
    rw [hadd₂]; exact hcoef₂
  have hηr₁' : ∀ᵐ x ∂(volume : Measure R3), P.η x ^ 2 = 1 ∨ (molR T (expW h₁) h₁ x = 0 ∧
      (Vg₁ + (molV T (expW h₁) h₁ - Vg₁)) x = 0 ∧ ∀ m, molG T (expW h₁) h₁ m x = 0) := by
    rw [hadd₁]; exact hηr₁
  have hηr₂' : ∀ᵐ x ∂(volume : Measure R3), P.η x ^ 2 = 1 ∨ (molR T (expW h₂) h₂ x = 0 ∧
      (Vg₂ + (molV T (expW h₂) h₂ - Vg₂)) x = 0 ∧ ∀ m, molG T (expW h₂) h₂ m x = 0) := by
    rw [hadd₂]; exact hηr₂
  have hcomp := compression_of_tailPackage hτ P hR6 he3 h13 h23 hL hc_min hdtn hγ₁ hγ₂ hCγ₁ hCγ₂
    hχ₁ hχ₂ hne₁ hne₂ hc₁ hc₂ hb hout _ _ _ _ _ _ _ _ hcoef₁' hcoef₂' hηr₁' hηr₂' hW₁ hW₂
  rw [hadd₁, hadd₂] at hcomp
  obtain ⟨k₁, m₁, hk₁, hm₁, hrk₁, -, -, hWn₁, -⟩ := hP₁
  obtain ⟨k₂, m₂, hk₂, hm₂, hrk₂, -, -, hWn₂, -⟩ := hP₂
  have hsplit' : QT (continuous_ηC P) (hasCompactSupport_ηC P) h₁ h₂ T τ F he3 = QA + QB := hsplit
  have hbd := trNormW_le_of_compression h₁p h₁m h₂p h₂m hrk₁ hrk₂ (Q := QT (continuous_ηC P)
    (hasCompactSupport_ηC P) h₁ h₂ T τ F he3) hcomp hsplit' hA hB hPB
  have hr₁ := rank_le_of_tailPackage hδ hδ' hk₁ hm₁
  have hr₂ := rank_le_of_tailPackage hδ hδ' hk₂ hm₂
  have hK : (((k₁ + 4 * m₁) + (k₂ + 4 * m₂) : ℕ) : ℝ) ≤ (Mlow₁ + Mlow₂) / δ +
      4 * (τ * ballE R / (8 * π ^ 3) * ((∫ x, Vb₁ x) + ∫ x, Vb₂ x)) / δ' := by
    push_cast at hr₁ hr₂ ⊢
    have e : 4 * (τ * ballE R / (8 * π ^ 3) * ((∫ x, Vb₁ x) + ∫ x, Vb₂ x)) / δ' =
        4 * (τ * ballE R / (8 * π ^ 3) * ∫ x, Vb₁ x) / δ' +
          4 * (τ * ballE R / (8 * π ^ 3) * ∫ x, Vb₂ x) / δ' := by ring
    rw [e, add_div]
    linarith
  unfold trNormQT
  rw [dite_eq_left_of_eq_true (eq_true he3)]
  refine hbd.trans ?_
  gcongr

end MathlibExt.Analysis.Scattering.W12FrameInstance3D
