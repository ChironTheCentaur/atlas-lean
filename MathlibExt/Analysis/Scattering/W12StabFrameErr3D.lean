/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12TraceDecayAssembly3D

/-!
# The per-frame trace bound without equal data (CAL-STAB-ROUGH-W12, rung SB6a)

RC1's per-frame bound (`W12SourceTailSplit3D.trNormQT_le_of_packages_split`) uses the equal-data
hypothesis exactly once: through `compression_of_tailPackage`, i.e. Proposition 2.7
`P Q P = P N P`. Here that step is replaced by the trivial identity `P Q P = P N P + E` with
`E := P Q P − P N P` (`compDefect`), so the bound holds for **any** two media, with the extra term
`trNormB wBasis E`. The data error enters only through a bound on `trNormB wBasis E`
(SB4 slice 3c, `W12StabTraceErr3D`, a named input of SB6).

* `compDefect`, `compress_eq_add_compDefect`;
* `trNormW_le_of_compression_err`: abstract split bound with the defect term;
* `trNormQT_le_of_packages_split_err`: the per-frame bound, no DtN hypothesis.
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12StabFrameErr3D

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
open MathlibExt.Analysis.Scattering.W12FrameInstance3D
open MathlibExt.Analysis.Scattering.W12TraceBound3D
open MathlibExt.Analysis.Scattering.W12SourceColumns3D
open MathlibExt.Analysis.Scattering.W12TailInverse3D
open MathlibExt.Analysis.Scattering.W12AdjointFrame3D
open MathlibExt.Analysis.Scattering.W12SourceFourier3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.InnerProductSpace.HSCalculus
open MathlibExt.Analysis.Scattering.W12SourceTailSplit3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)
local notation "L2" => Lp ℂ 2 (volume : Measure R3)

/-! ## Section 1: the compression defect -/

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The compression defect `E = P Q P − P N P` (zero under Proposition 2.7). -/
def compDefect (P Q N : H →L[ℂ] H) : H →L[ℂ] H := P ∘L Q ∘L P - P ∘L N ∘L P

theorem compress_eq_add_compDefect (P Q N : H →L[ℂ] H) :
    P ∘L Q ∘L P = P ∘L N ∘L P + compDefect P Q N := by
  unfold compDefect; abel

end Abstract

section Compression

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- `trNormW_le_of_compression_gen` with Proposition 2.7 holding only up to a defect `E`. -/
theorem trNormW_le_of_compression_err {F₁ F₂ W₁ W₂ : L →L[ℂ] L} {C₁p C₂m : Weights →L[ℂ] L}
    {k₁ k₂ : ℕ} (hF₁ : RankLe F₁ k₁) (hF₂ : RankLe F₂ k₂) {Q N E QA QB : Weights →L[ℂ] Weights}
    (hcomp : (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection ∘L Q ∘L
        (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection =
      (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection ∘L N ∘L
        (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection + E)
    (hN : TrSummable wBasis ((compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection ∘L N ∘L
        (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection)) {X : ℝ≥0∞}
    (hX : trNormB wBasis ((compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection ∘L N ∘L
        (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection) ≤ X)
    (hE : TrSummable wBasis E)
    (hsplit : Q = QA + QB) {MA : ℝ} (hA : BesselBound QA MA) (hB : TrSummable wBasis QB)
    (hPB : TrSummable wBasis ((compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection ∘L QB ∘L
      (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection)) :
    trNormW Q ≤ X + ENNReal.ofReal (2 * (√((k₁ + k₂ : ℕ) : ℝ) * √MA)) + trNormB wBasis E +
      trNormW QB +
      trNormW ((compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection ∘L QB ∘L
        (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection) := by
  obtain ⟨hfd₁, hr₁⟩ := hF₁.finrank_range
  obtain ⟨hfd₂, hr₂⟩ := hF₂.finrank_range
  obtain ⟨hfd, hk⟩ := finrank_compat_orthogonal_le F₁ F₂ W₁ W₂ C₁p C₂m
  have hPQP : TrSummable wBasis ((compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection ∘L Q ∘L
      (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection) := by
    rw [hcomp]; exact trSummable_add hN hE
  have hsp := trNormB_le_of_split (compat F₁ F₂ W₁ W₂ C₁p C₂m) wBasis hsplit hA
    (hk.trans (add_le_add hr₁ hr₂)) hPQP hB hPB
  have hadd := trNormB_add_le wBasis hN hE
  unfold trNormW
  rw [hcomp] at hsp
  refine hsp.trans ?_
  calc _ ≤ (X + trNormB wBasis E) + ENNReal.ofReal (2 * (√((k₁ + k₂ : ℕ) : ℝ) * √MA)) +
        trNormB wBasis QB + trNormB wBasis ((compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection ∘L QB ∘L
          (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection) := by
        gcongr
        exact hadd.trans (add_le_add hX le_rfl)
    _ = _ := by ring

end Compression

/-! ## Section 2: the per-frame bound without equal data -/

section Frame

variable {τ R : ℝ} {F : HabFrame}

/-- The compressing projection of the frame (both packages). -/
def frameP (T : ℝ) (hτ : 0 < τ) (P : PieceData τ F) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h₁ h₂ : R3 → ℝ) (Fr₁ Fr₂ W₁ W₂ : L2 →L[ℂ] L2) : Weights →L[ℂ] Weights :=
  (compat Fr₁ Fr₂ W₁ W₂
    (srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
      (molR T (expW h₁) h₁) (molV T (expW h₁) h₁) (molG T (expW h₁) h₁))
    (srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
      (molR T (expW h₂) h₂) (molV T (expW h₂) h₂) (molG T (expW h₂) h₂))).starProjection

/-- The difference of the two response operators (the `N` of Proposition 2.7). -/
def frameN (T : ℝ) (hτ : 0 < τ) (P : PieceData τ F) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h₁ h₂ : R3 → ℝ) (_Fr₁ _Fr₂ W₁ W₂ : L2 →L[ℂ] L2) : Weights →L[ℂ] Weights :=
  respOp W₁
      (srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
        (molR T (expW h₁) h₁) (molV T (expW h₁) h₁) (molG T (expW h₁) h₁))
      (srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
        (molR T (expW h₁) h₁) (molV T (expW h₁) h₁) (molG T (expW h₁) h₁)) -
    respOp W₂
      (srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
        (molR T (expW h₂) h₂) (molV T (expW h₂) h₂) (molG T (expW h₂) h₂))
      (srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
        (molR T (expW h₂) h₂) (molV T (expW h₂) h₂) (molG T (expW h₂) h₂))

/-- The frame's compression defect `E = P Q_T P − P N P`; Proposition 2.7 says `E = 0` under
equal data. This is the quantity the data-error trace bound (SB4 slice 3c) controls. -/
def frameDefect (T : ℝ) (hτ : 0 < τ) (P : PieceData τ F) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h₁ h₂ : R3 → ℝ) (Fr₁ Fr₂ W₁ W₂ : L2 →L[ℂ] L2) : Weights →L[ℂ] Weights :=
  compDefect (frameP T hτ P he3 h₁ h₂ Fr₁ Fr₂ W₁ W₂)
    (QT (continuous_ηC P) (hasCompactSupport_ηC P) h₁ h₂ T τ F he3)
    (frameN T hτ P he3 h₁ h₂ Fr₁ Fr₂ W₁ W₂)

set_option maxHeartbeats 1600000 in
-- carries two tail packages and the four source bounds
/-- **Per-frame bound without equal data.** RC1's `trNormQT_le_of_packages_split` with the
equal-data hypothesis (and every hypothesis used only for Proposition 2.7) removed, at the cost
of the defect term `trNormB wBasis (frameDefect …)`. -/
theorem trNormQT_le_of_packages_split_err (T : ℝ) (hτ : 0 < τ) (P : PieceData τ F)
    (hη1 : ∀ x, |P.η x| ≤ 1) {e3 : R3} (he3 : ‖e3‖ = 1) {h₁ h₂ : R3 → ℝ}
    (Vg₁ Vg₂ : Lp ℂ ∞ (volume : Measure R3)) {Fr₁ W₁ Fr₂ W₂ : L2 →L[ℂ] L2} {Vb₁ Vb₂ : R3 → ℝ}
    {hVm₁ : Measurable Vb₁} {hVm₂ : Measurable Vb₂} {Mb : ℝ} {hVM₁ : ∀ x, Vb₁ x ≤ Mb}
    {hVM₂ : ∀ x, Vb₂ x ≤ Mb} {C δ δ' Mlow₁ Mlow₂ : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ')
    (hP₁ : TailPackage hτ R P (molR T (expW h₁) h₁) Vg₁ (molV T (expW h₁) h₁ - Vg₁)
      (molG T (expW h₁) h₁) hVm₁ hVM₁ δ δ' C Mlow₁ Fr₁ W₁)
    (hP₂ : TailPackage hτ R P (molR T (expW h₂) h₂) Vg₂ (molV T (expW h₂) h₂ - Vg₂)
      (molG T (expW h₂) h₂) hVm₂ hVM₂ δ δ' C Mlow₂ Fr₂ W₂)
    (hV0₁ : ∀ x, 0 ≤ Vb₁ x)
    (hV0₂ : ∀ x, 0 ≤ Vb₂ x)
    (hVt₁ : ((molV T (expW h₁) h₁ - Vg₁ : Lp ℂ ∞ (volume : Measure R3)) : R3 → ℂ) =ᵐ[volume]
      fun x => (Vb₁ x : ℂ))
    (hVt₂ : ((molV T (expW h₂) h₂ - Vg₂ : Lp ℂ ∞ (volume : Measure R3)) : R3 → ℂ) =ᵐ[volume]
      fun x => (Vb₂ x : ℂ))
    (hVi₁ : Integrable Vb₁)
    (hVi₂ : Integrable Vb₂)
    {M₁p M₁m M₂p M₂m : ℝ}
    (h₁p : BesselBound (srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
      (molR T (expW h₁) h₁) Vg₁ (molG T (expW h₁) h₁)) M₁p)
    (h₁m : BesselBound (srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
      (molR T (expW h₁) h₁) Vg₁ (molG T (expW h₁) h₁)) M₁m)
    (h₂p : BesselBound (srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
      (molR T (expW h₂) h₂) Vg₂ (molG T (expW h₂) h₂)) M₂p)
    (h₂m : BesselBound (srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
      (molR T (expW h₂) h₂) Vg₂ (molG T (expW h₂) h₂)) M₂m)
    {QA QB : Weights →L[ℂ] Weights}
    (hsplit : QT (continuous_ηC P) (hasCompactSupport_ηC P) h₁ h₂ T τ F he3 = QA + QB)
    {MA : ℝ}
    (hA : BesselBound QA MA)
    (hB : TrSummable wBasis QB)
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
          (molR T (expW h₂) h₂) (molV T (expW h₂) h₂) (molG T (expW h₂) h₂))).starProjection))
    (hdef : TrSummable wBasis (frameDefect T hτ P he3 h₁ h₂ Fr₁ Fr₂ W₁ W₂)) :
    trNormQT (continuous_ηC P) (hasCompactSupport_ηC P) h₁ h₂ T τ F e3 ≤
      ENNReal.ofReal (2 * C * ((√M₁m + √(∫ x, Vb₁ x)) * (√M₁p + √(∫ x, Vb₁ x)))) +
      ENNReal.ofReal (2 * C * ((√M₂m + √(∫ x, Vb₂ x)) * (√M₂p + √(∫ x, Vb₂ x)))) +
      ENNReal.ofReal (2 * (√((Mlow₁ + Mlow₂) / δ +
        4 * (τ * ballE R / (8 * π ^ 3) * ((∫ x, Vb₁ x) + ∫ x, Vb₂ x)) / δ') * √MA)) +
      trNormB wBasis (frameDefect T hτ P he3 h₁ h₂ Fr₁ Fr₂ W₁ W₂) +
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
  obtain ⟨k₁, m₁, hk₁, hm₁, hrk₁, -, -, hWn₁, hWU₁, hUW₁, hUWU₁⟩ := hP₁
  obtain ⟨k₂, m₂, hk₂, hm₂, hrk₂, -, -, hWn₂, hWU₂, hUW₂, hUWU₂⟩ := hP₂
  have hsplit' : QT (continuous_ηC P) (hasCompactSupport_ηC P) h₁ h₂ T τ F he3 = QA + QB := hsplit
  have hη1' : ∀ x, ‖ηC P x‖ ≤ 1 := fun x => by
    simp only [ηC, Complex.norm_real, Real.norm_eq_abs]; exact hη1 x
  have e₁p := srcPlus_add_tail hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
    (molR T (expW h₁) h₁) Vg₁ _ (molG T (expW h₁) h₁) hVm₁ hVM₁ hV0₁ hVt₁
  have e₁m := srcMinus_add_tail hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
    (molR T (expW h₁) h₁) Vg₁ _ (molG T (expW h₁) h₁) hVm₁ hVM₁ hV0₁ hVt₁
  have e₂p := srcPlus_add_tail hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
    (molR T (expW h₂) h₂) Vg₂ _ (molG T (expW h₂) h₂) hVm₂ hVM₂ hV0₂ hVt₂
  have e₂m := srcMinus_add_tail hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
    (molR T (expW h₂) h₂) Vg₂ _ (molG T (expW h₂) h₂) hVm₂ hVM₂ hV0₂ hVt₂
  rw [hadd₁] at e₁p e₁m
  rw [hadd₂] at e₂p e₂m
  have s₁p := besselBound_tailSrc (τ := τ) F (continuous_ηC P) (hasCompactSupport_ηC P) e3 hVm₁
    hVM₁ hV0₁ hη1' hVi₁
  have s₁m := besselBound_tailSrcConj (τ := τ) F (continuous_ηC P) (hasCompactSupport_ηC P) e3
    hVm₁ hVM₁ hV0₁ hη1' hVi₁
  have s₂p := besselBound_tailSrc (τ := τ) F (continuous_ηC P) (hasCompactSupport_ηC P) e3 hVm₂
    hVM₂ hV0₂ hη1' hVi₂
  have s₂m := besselBound_tailSrcConj (τ := τ) F (continuous_ηC P) (hasCompactSupport_ηC P) e3
    hVm₂ hVM₂ hV0₂ hη1' hVi₂
  obtain ⟨hNs, hNb⟩ := trNormB_compress_split_sub_le wBasis
    (isSelfAdjoint_starProjection (compat Fr₁ Fr₂ W₁ W₂
      (srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
        (molR T (expW h₁) h₁) (molV T (expW h₁) h₁) (molG T (expW h₁) h₁))
      (srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
        (molR T (expW h₂) h₂) (molV T (expW h₂) h₂) (molG T (expW h₂) h₂)))).adjoint_eq
    (Submodule.starProjection_norm_le _) h₁m s₁m h₁p s₁p h₂m s₂m h₂p s₂p
    hWn₁ hWU₁ hUW₁ hUWU₁ hWn₂ hWU₂ hUW₂ hUWU₂
  rw [← e₁p, ← e₁m, ← e₂p, ← e₂m] at hNs hNb
  have hcomp := compress_eq_add_compDefect (frameP T hτ P he3 h₁ h₂ Fr₁ Fr₂ W₁ W₂)
    (QT (continuous_ηC P) (hasCompactSupport_ηC P) h₁ h₂ T τ F he3)
    (frameN T hτ P he3 h₁ h₂ Fr₁ Fr₂ W₁ W₂)
  have hbd := trNormW_le_of_compression_err hrk₁ hrk₂ (Q := QT (continuous_ηC P)
    (hasCompactSupport_ηC P) h₁ h₂ T τ F he3) hcomp hNs hNb hdef hsplit' hA hB hPB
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
  exact le_rfl

end Frame


/-! ## Section 3: the per-frame bound for the mollified family, with a data-error input -/

open MathlibExt.Analysis.Scattering.W12MollifiedGrad3D
open MathlibExt.Analysis.Scattering.W12MollifiedLimits3D
open MathlibExt.Analysis.Scattering.W12MollifiedL2Limit3D
open MathlibExt.Analysis.Scattering.W12HighCoercive3D
open MathlibExt.Analysis.Scattering.W12RefOpBound3D
open MathlibExt.Analysis.Scattering.W12ReferenceOp3D
open MathlibExt.Analysis.Scattering.W12UniformConstants3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open Filter Set Metric Topology
open MathlibExt.Analysis.Scattering.W12LowPiecesHS3D
open MathlibExt.Analysis.Scattering.W12SourceBound3D
open MeasureTheory Filter Set Metric Real Topology
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D (unitE)
open MathlibExt.Analysis.Scattering.W12FreeKernel3D
open MathlibExt.Analysis.Scattering.W12FreeQRankOne3D
open MathlibExt.Analysis.Scattering.W12WindowLemma3D
open MathlibExt.Analysis.Scattering.W12WindowMajorant3D
open MathlibExt.Analysis.Scattering.W12FTKernel3D
open MathlibExt.Analysis.Scattering.W12FreeKernelSymbol3D
open MathlibExt.Analysis.Scattering.W12PointMassTrace3D
open MeasureTheory Filter
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal _root_.InnerProductSpace
open MathlibExt.Analysis.Scattering.W12MollifiedRates3D
open MathlibExt.Analysis.Scattering.W12FTWindow3D
open MathlibExt.Analysis.Scattering.W12MollifiedRate3D
open MathlibExt.Analysis.Scattering.W12TraceAverage3D
open MathlibExt.Analysis.Scattering.W12TraceDecayRates3D
open MathlibExt.Analysis.Scattering.W12CalderonCapstone3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.W12LogRatioTest3D
open MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D
open MathlibExt.Analysis.Scattering.W12TraceDecayAssembly3D

variable {h₁ h₂ : R3 → ℝ} {R₀ : ℝ} {a₁ a₂ : R3 → R3} {B : ℝ} {T τ : ℝ} {F : HabFrame}

/-- **The data-error trace input** (the named input of SB6, discharged by SB4 slice 3c). For
every pair of tail packages of the two mollified media (the packages that
`W12TraceDecayAssembly3D.trNormQT_le_frameA` builds), the compression defect
`E = P Q_T P − P N P` of the frame is trace class with `‖E‖₁ ≤ D`. Under equal data `E = 0`
(Proposition 2.7), so `D = 0` works there. -/
def FrameDataBound (hh₁ : MemLp h₁ 2 volume) (hB₁ : ∀ x, |h₁ x| ≤ B)
    (hh₂ : MemLp h₂ 2 volume) (hB₂ : ∀ x, |h₂ x| ≤ B) (hT : 1 ≤ T) (hτ : τ ∈ Icc T (2 * T))
    (P : PieceData τ F) {e3 : R3} (he3 : ‖e3‖ = 1) (D : ℝ) : Prop :=
  ∀ Fr₁ W₁ Fr₂ W₂ : L2 →L[ℂ] L2,
    TailPackage (zero_lt_one.trans_le (hT.trans hτ.1)) (molRad B) P (molR T (expW h₁) h₁)
      (molVg T h₁) (molV T (expW h₁) h₁ - molVg T h₁) (molG T (expW h₁) h₁)
      (measurable_molVb T hh₁ B) (molVb_le hT hh₁ hB₁) (molDelta B) (molDelta' B) (molC B)
      (lowMol B T τ h₁ + lowMol B T τ h₁ + lowMol B T τ h₁) Fr₁ W₁ →
    TailPackage (zero_lt_one.trans_le (hT.trans hτ.1)) (molRad B) P (molR T (expW h₂) h₂)
      (molVg T h₂) (molV T (expW h₂) h₂ - molVg T h₂) (molG T (expW h₂) h₂)
      (measurable_molVb T hh₂ B) (molVb_le hT hh₂ hB₂) (molDelta B) (molDelta' B) (molC B)
      (lowMol B T τ h₂ + lowMol B T τ h₂ + lowMol B T τ h₂) Fr₂ W₂ →
    TrSummable wBasis (frameDefect T (zero_lt_one.trans_le (hT.trans hτ.1)) P he3 h₁ h₂
        Fr₁ Fr₂ W₁ W₂) ∧
      trNormB wBasis (frameDefect T (zero_lt_one.trans_le (hT.trans hτ.1)) P he3 h₁ h₂
        Fr₁ Fr₂ W₁ W₂) ≤ ENNReal.ofReal D

set_option maxHeartbeats 1600000 in
-- instantiates the per-frame bound without equal data: two media, two packages, four sources
/-- **The per-frame bound for the mollified family, any two media.**
`W12TraceDecayAssembly3D.trNormQT_le_frameA` with the equal-data hypothesis (and the box
hypotheses used only for it) replaced by the data-error input `FrameDataBound … D`:
`‖Q_T‖₁ ≤ frameA + 2 √K(T,τ) √M_A + D`. -/
theorem trNormQT_le_frameA_err
    (hh₁ : MemLp h₁ 2 volume) (hB₁ : ∀ x, |h₁ x| ≤ B) (hR₁ : ∀ y, R₀ < ‖y‖ → h₁ y = 0)
    (hw₁ : HasWeakGrad h₁ a₁) (ha₁ : MemLp a₁ 2 volume)
    (hh₂ : MemLp h₂ 2 volume) (hB₂ : ∀ x, |h₂ x| ≤ B) (hR₂ : ∀ y, R₀ < ‖y‖ → h₂ y = 0)
    (hw₂ : HasWeakGrad h₂ a₂) (ha₂ : MemLp a₂ 2 volume)
    {T τ : ℝ} (hT : 1 ≤ T) (hτ : τ ∈ Icc T (2 * T)) (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0)
    {η₀ : R3 → ℝ} (P : PieceData τ F) (hPη : P.η = η₀) (hR6 : HabRealise6 τ F P.Φ P.DΦ)
    (h01 : ∀ x, |η₀ x| ≤ 1) (hone : ∀ x, ‖x‖ ≤ R₀ + 1 → η₀ x = 1)
    (φ : Lp ℂ ∞ (volume : Measure R3)) (hφ : Integrable (fun x => φ x))
    (hηφ : ∀ᵐ x ∂(volume : Measure R3), conj ((η₀ x : ℂ)) * (η₀ x : ℂ) = 1 ∨ φ x = 0)
    (hη : Continuous (fun x => (η₀ x : ℂ))) (hηc : HasCompactSupport (fun x => (η₀ x : ℂ)))
    {D : ℝ} (hD : FrameDataBound hh₁ hB₁ hh₂ hB₂ hT hτ P he3 D) :
    trNormQT hη hηc h₁ h₂ T τ F e3 ≤ frameA η₀ B T τ F e3 h₁ h₂ hh₁ hh₂ φ +
      ENNReal.ofReal (2 * (√(Kmol B h₁ h₂ hh₁ hh₂ T τ) *
        √((hsKer (kerF (gTil T h₁ a₁ h₂ a₂) (fun x => φ x)) τ F e3).toReal))) +
      ENNReal.ofReal D := by
  subst hPη
  have hτ0 : 0 < τ := by linarith [hτ.1]
  have hT0 : 0 < T := by linarith
  -- sources: the infinite case is trivial
  by_cases hfin : srcA P.η T τ F e3 h₁ ≠ ⊤ ∧ srcA P.η T τ F e3 h₂ ≠ ⊤
  swap
  · have hC : ENNReal.ofReal (2 * molC B) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (by linarith [W12TraceDecayAssembly3D.one_le_molC B])).ne'
    have htop : frameA P.η B T τ F e3 h₁ h₂ hh₁ hh₂ φ = ⊤ := by
      rw [not_and_or, not_not, not_not] at hfin
      unfold frameA
      rcases hfin with e | e <;> rw [e] <;> simp only [top_add, add_top, ENNReal.mul_top hC]
    rw [htop, top_add, top_add]; exact le_top
  obtain ⟨hf₁p, hf₁m⟩ := srcHS_ne_top_of_srcA hfin.1
  obtain ⟨hf₂p, hf₂m⟩ := srcHS_ne_top_of_srcA hfin.2
  -- the cut-off and the far field
  have h01' : ∀ x, |P.η x| ≤ 1 := h01
  have hηC1 : ∀ x, ‖x‖ ≤ R₀ + 1 → conj (ηC P x) * ηC P x = 1 := fun x hx => by
    simp [ηC, hone x hx]
  -- the three low pieces (b5) and the tail packages
  have hlow : ∀ {h : R3 → ℝ} (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
      (hR : ∀ y, R₀ < ‖y‖ → h y = 0), ∃ Fr W : L2 →L[ℂ] L2,
      TailPackage hτ0 (molRad B) P (molR T (expW h) h)
        (molVg T h) (molV T (expW h) h - molVg T h) (molG T (expW h) h)
        (measurable_molVb T hh B) (molVb_le hT hh hB) (molDelta B) (molDelta' B) (molC B)
        (lowMol B T τ h + lowMol B T τ h + lowMol B T τ h) Fr W := by
    intro h hh hB hR
    have hfar := molCoef_far T hh hB hR
    have hfarg := molVg_molG_far hT0.le hh hB hR
    obtain ⟨b1, b2, b3'⟩ := lowPieces_besselBound hτ0 (zero_le_one.trans (one_le_molRad hB))
      P.hΦ P.hD P.hη P.hηc P.hLφ P.hLd (molR T (expW h) h) (molVg T h) (molG T (expW h) h)
      (integrable_molR T hh hB hR) (integrable_molVg hT0.le hh hB hR) (integrable_molG T hh hB hR)
      (cut_sq_mul_ae hone (hfar.mono fun x hx hxR => (hx hxR).1))
      (cut_sq_mul_ae hone (hfarg.mono fun x hx hxR => (hx hxR).1))
      (fun m => cut_sq_mul_ae hone (hfarg.mono fun x hx hxR => (hx hxR).2 m))
    exact exists_tailPackage_mol hh hB hR hT hτ hτ0 P h01' b1 b2 b3'
  obtain ⟨Fr₁, W₁, hP₁⟩ := hlow hh₁ hB₁ hR₁
  obtain ⟨Fr₂, W₂, hP₂⟩ := hlow hh₂ hB₂ hR₂
  -- the four source Bessel bounds at `V_g`
  have h₁p := besselBound_srcPlus_srcHS F hτ0 (continuous_ηC P) (hasCompactSupport_ηC P) he3
    h13 h23 (molR T (expW h₁) h₁) (molVg T h₁) (molG T (expW h₁) h₁) P.hη P.hηc hR6 P.hLφ P.hLd
    hf₁p
  have h₁m := besselBound_srcMinus_srcHS F hτ0 (continuous_ηC P) (hasCompactSupport_ηC P) he3
    h13 h23 (molR T (expW h₁) h₁) (molVg T h₁) (molG T (expW h₁) h₁) P.hη P.hηc hR6 P.hLφ P.hLd
    hf₁m
  have h₂p := besselBound_srcPlus_srcHS F hτ0 (continuous_ηC P) (hasCompactSupport_ηC P) he3
    h13 h23 (molR T (expW h₂) h₂) (molVg T h₂) (molG T (expW h₂) h₂) P.hη P.hηc hR6 P.hLφ P.hLd
    hf₂p
  have h₂m := besselBound_srcMinus_srcHS F hτ0 (continuous_ηC P) (hasCompactSupport_ηC P) he3
    h13 h23 (molR T (expW h₂) h₂) (molVg T h₂) (molG T (expW h₂) h₂) P.hη P.hηc hR6 P.hLφ P.hLd
    hf₂m
  -- the free response split
  have hA := (besselBound_QA (τ := τ) (continuous_ηC P) (hasCompactSupport_ηC P) hh₁ hB₁ hR₁ hw₁ ha₁
    hh₂ hB₂ hR₂ hw₂ ha₂ F he3 h13 h23 hηC1 hφ hηφ T).1
  have hvB := hηr_vB hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ hηC1 hηφ T
  have hvBi := integrable_vB hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ hφ T
  have hQB := trNormW_freeQ_pot_le (τ := τ) F (continuous_ηC P) (hasCompactSupport_ηC P) he3 _ hvB
      hvBi
  obtain ⟨hdef, hDle⟩ := hD Fr₁ W₁ Fr₂ W₂ hP₁ hP₂
  have key := trNormQT_le_of_packages_split_err T hτ0 P h01' he3
    (molVg T h₁) (molVg T h₂) (molDelta_pos B) (molDelta'_pos B) hP₁ hP₂
    (molVb_nonneg T hh₁ B) (molVb_nonneg T hh₂ B) (molVt_ae hT hh₁ hB₁ hR₁)
    (molVt_ae hT hh₂ hB₂ hR₂) (integrable_molVb hT hh₁ hB₁ hR₁) (integrable_molVb hT hh₂ hB₂ hR₂)
    h₁p h₁m h₂p h₂m (qT_eq_qA_add_qB (continuous_ηC P) (hasCompactSupport_ηC P) T τ F he3 h₁ h₂ φ)
    hA hQB.1 (trNormW_compress_freeQ_pot_le (τ := τ) F (continuous_ηC P) (hasCompactSupport_ηC P)
        he3 _
      hvB hvBi _).1 hdef
  refine key.trans ?_
  have hC : 0 ≤ molC B := zero_le_one.trans (W12TraceDecayAssembly3D.one_le_molC B)
  have hc : ENNReal.ofReal ((2 * π) ^ 3)⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
  set c' := ENNReal.ofReal ((2 * π) ^ 3)⁻¹
  have e₁ : _ ≤ ENNReal.ofReal (2 * molC B) *
      (c' * srcHS (srcWeight P.η (fun x => conj (P.η x : ℂ))
        (molR T (expW h₁) h₁) (molVg T h₁) (molG T (expW h₁) h₁) τ) τ F.neg e3 +
       c' * srcHS (srcWeight P.η (fun x => (P.η x : ℂ))
        (molR T (expW h₁) h₁) (molVg T h₁) (molG T (expW h₁) h₁) τ) τ F e3 +
       ENNReal.ofReal (2 * ∫ x, molVb T h₁ hh₁ B x)) :=
    ofReal_split_toReal_le hC (ENNReal.mul_ne_top hc hf₁m) (ENNReal.mul_ne_top hc hf₁p)
      (integral_nonneg (molVb_nonneg T hh₁ B))
  have e₂ : _ ≤ ENNReal.ofReal (2 * molC B) *
      (c' * srcHS (srcWeight P.η (fun x => conj (P.η x : ℂ))
        (molR T (expW h₂) h₂) (molVg T h₂) (molG T (expW h₂) h₂) τ) τ F.neg e3 +
       c' * srcHS (srcWeight P.η (fun x => (P.η x : ℂ))
        (molR T (expW h₂) h₂) (molVg T h₂) (molG T (expW h₂) h₂) τ) τ F e3 +
       ENNReal.ofReal (2 * ∫ x, molVb T h₂ hh₂ B x)) :=
    ofReal_split_toReal_le hC (ENNReal.mul_ne_top hc hf₂m) (ENNReal.mul_ne_top hc hf₂p)
      (integral_nonneg (molVb_nonneg T hh₂ B))
  have eK : ENNReal.ofReal (2 * (√((lowMol B T τ h₁ + lowMol B T τ h₁ + lowMol B T τ h₁ +
      (lowMol B T τ h₂ + lowMol B T τ h₂ + lowMol B T τ h₂)) / molDelta B +
      4 * (τ * ballE (molRad B) / (8 * π ^ 3) *
        ((∫ x, molVb T h₁ hh₁ B x) + ∫ x, molVb T h₂ hh₂ B x)) / molDelta' B) *
      √(hsKer (kerF (gTil T h₁ a₁ h₂ a₂) fun x => φ x) τ F e3).toReal)) ≤
      ENNReal.ofReal (2 * (√(Kmol B h₁ h₂ hh₁ hh₂ T τ) *
        √((hsKer (kerF (gTil T h₁ a₁ h₂ a₂) fun x => φ x) τ F e3).toReal))) := by
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr
    exact le_max_right _ _
  have hQP := (trNormW_compress_freeQ_pot_le (τ := τ) F (continuous_ηC P)
    (hasCompactSupport_ηC P) he3 _ hvB hvBi
    (compat Fr₁ Fr₂ W₁ W₂
      (srcPlus hτ0.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
        (molR T (expW h₁) h₁) (molV T (expW h₁) h₁) (molG T (expW h₁) h₁))
      (srcMinus hτ0.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
        (molR T (expW h₂) h₂) (molV T (expW h₂) h₂) (molG T (expW h₂) h₂)))).2
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add e₁ e₂) eK) hDle) hQB.2)
    hQP).trans
    (le_of_eq ?_)
  unfold frameA srcA
  ring

/-- **The data-error input is consistent: equal data gives `D = 0`.** Under RC1's
equal-DtN hypothesis, Proposition 2.7 (`compression_of_tailPackage`) makes the defect vanish for
every pair of tail packages, so `FrameDataBound … 0` holds. -/
theorem frameDataBound_zero_of_equalDtN
    (hh₁ : MemLp h₁ 2 volume) (hB₁ : ∀ x, |h₁ x| ≤ B) (hR₁ : ∀ y, R₀ < ‖y‖ → h₁ y = 0)
    (hh₂ : MemLp h₂ 2 volume) (hB₂ : ∀ x, |h₂ x| ≤ B) (hR₂ : ∀ y, R₀ < ‖y‖ → h₂ y = 0)
    (hT : 1 ≤ T) (hτ : τ ∈ Icc T (2 * T)) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0)
    (P : PieceData τ F) (hR6 : HabRealise6 τ F P.Φ P.DΦ)
    (hone : ∀ x, ‖x‖ ≤ R₀ + 1 → P.η x = 1)
    {L c_min C_max : ℝ} (hL : 0 < L) (hLR : 2 * (R₀ + 2) ≤ L) (hc_min : 0 < c_min)
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 (expW h₁))}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 (expW h₂))}
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) :
    FrameDataBound hh₁ hB₁ hh₂ hB₂ hT hτ P he3 0 := by
  intro Fr₁ W₁ Fr₂ W₂ hP₁ hP₂
  have hτ0 : 0 < τ := zero_lt_one.trans_le (hT.trans hτ.1)
  have hηr : ∀ {h : R3 → ℝ}, MemLp h 2 volume → (∀ x, |h x| ≤ B) → (∀ y, R₀ < ‖y‖ → h y = 0) →
      ∀ᵐ x ∂(volume : Measure R3), P.η x ^ 2 = 1 ∨ (molR T (expW h) h x = 0 ∧
        molV T (expW h) h x = 0 ∧ ∀ m, molG T (expW h) h m x = 0) := fun hh hB hR => by
    filter_upwards [molCoef_far T hh hB hR] with x hx
    by_cases hxR : ‖x‖ ≤ R₀ + 1
    · exact Or.inl (by rw [hone x hxR]; norm_num)
    · exact Or.inr (hx (not_le.1 hxR))
  have hadd₁ : molVg T h₁ + (molV T (expW h₁) h₁ - molVg T h₁) = molV T (expW h₁) h₁ :=
    add_sub_cancel _ _
  have hadd₂ : molVg T h₂ + (molV T (expW h₂) h₂ - molVg T h₂) = molV T (expW h₂) h₂ :=
    add_sub_cancel _ _
  obtain ⟨hW₁, hW₂⟩ := inverses_of_tailPackage hτ0 P _ _ _ _ _ _ _ _ hP₁ hP₂
  have hcoef₁ := molCoef_ae' T hh₁ hB₁ hR₁
  have hcoef₂ := molCoef_ae' T hh₂ hB₂ hR₂
  have hηr₁ := hηr hh₁ hB₁ hR₁
  have hηr₂ := hηr hh₂ hB₂ hR₂
  rw [← hadd₁] at hcoef₁ hηr₁
  rw [← hadd₂] at hcoef₂ hηr₂
  obtain ⟨N₁, hN₁⟩ := exists_isCut_molChi T (hh₁.locallyIntegrable (by norm_num)) hR₁
  obtain ⟨N₂, hN₂⟩ := exists_isCut_molChi T (hh₂.locallyIntegrable (by norm_num)) hR₂
  have hcomp := compression_of_tailPackage hτ0 P hR6 he3 h13 h23 hL hc_min hdtn
    (aesm_expW hh₁) (aesm_expW hh₂) (abs_expW_le_exp hB₁) (abs_expW_le_exp hB₂)
    (contDiff_molChi T (hh₁.locallyIntegrable (by norm_num)))
    (contDiff_molChi T (hh₂.locallyIntegrable (by norm_num)))
    (fun x => (molChi_pos T h₁ x).ne') (fun x => (molChi_pos T h₂ x).ne') hN₁ hN₂
    (vanishesBoxBdryR_molChi T hR₁ hR₂ hL hLR) (hout_molChi T hR₁ hR₂ hLR)
    _ _ _ _ _ _ _ _ hcoef₁ hcoef₂ hηr₁ hηr₂ hW₁ hW₂
  rw [hadd₁, hadd₂] at hcomp
  have h0 : frameDefect T hτ0 P he3 h₁ h₂ Fr₁ Fr₂ W₁ W₂ = 0 := sub_eq_zero.2 hcomp
  rw [h0]
  refine ⟨fun Z _ => by simp, ?_⟩
  simp [trNormB, trB]

end MathlibExt.Analysis.Scattering.W12StabFrameErr3D
