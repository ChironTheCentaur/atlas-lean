/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticQBlockSplit3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepDataR3D

/-!
# Data of the split q block (Theorem A, q rate chain, step R1)

The represented Step 0 data of the A-only pair (from the radius-`R` A² representation, the
`g`-differences being `0`), of the q-only pair (the `g`-differences themselves, `a2Sq = 0`), and
Lemma aq's data class for the conjugated difference potential.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Metric LineDeriv
open scoped ENNReal NNReal SchwartzMap ComplexConjugate FourierTransform
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcLoc3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothErr3D
open MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D
open MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJForm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticTwist3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroAmp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire2_3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticGoodSet3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcQGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSolB3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJBound3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Final3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroPieces3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJUnif3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilinGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MeasureTheory Filter Topology FourierTransform
open scoped SchwartzMap ENNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.HabermanBrownCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticDataTerm3D
open MeasureTheory
open scoped ENNReal SchwartzMap ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Block3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1BlockUnif3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2StepZero3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1BlockRep3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothErrR3D
open MeasureTheory Metric
open scoped FourierTransform InnerProductSpace
open MathlibExt.Analysis.Scattering.UnboundedMagneticQIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQRate3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAWiring3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAClassFacts3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPlane3D
open scoped ENNReal
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseHolder3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseExp3D
open MeasureTheory Filter
open scoped SchwartzMap ENNReal LineDeriv FourierTransform
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJFrame3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQRem3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQFrame3D
open scoped SchwartzMap ENNReal LineDeriv FourierTransform ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticQFrameW3D
open MeasureTheory Filter Metric
open MathlibExt.Analysis.Scattering.UnboundedMagneticCutPhi3D
open scoped ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticQGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticClassR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1BlockRepR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQChainR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQGood2_3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseHolderR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseBall3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseSize3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQBlockR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroIdent3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBoth3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQRemSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAmpConj3D
open MathlibExt.Analysis.Scattering.HabermanLocalization3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQChainSplit3D
open MeasureTheory Filter Metric LineDeriv
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Newton3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Rep3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepData3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQBlockSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepDataR3D

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQRateReps3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem habAqData_qDiffC {ρ : ℝ} {P₁ P₂ : MagPot} (h₁ : HabAqData ρ P₁.g0 P₁.g)
    (h₂ : HabAqData ρ P₂.g0 P₂.g) : HabAqData ρ (qDiffC P₁ P₂).g0 (qDiffC P₁ P₂).g := by
  obtain ⟨i₁, m₁, s₁, g₁⟩ := h₁
  obtain ⟨i₂, m₂, s₂, g₂⟩ := h₂
  have hsupp : ∀ {f₁ f₂ : R3 → ℂ}, Function.support f₁ ⊆ closedBall 0 ρ →
      Function.support f₂ ⊆ closedBall 0 ρ →
      Function.support (fun x => conj (f₁ x - f₂ x)) ⊆ closedBall 0 ρ := by
    intro f₁ f₂ h₁ h₂ x hx
    by_contra hc
    have e₁ : f₁ x = 0 := Function.notMem_support.1 fun h => hc (h₁ h)
    have e₂ : f₂ x = 0 := Function.notMem_support.1 fun h => hc (h₂ h)
    exact hx (by simp [e₁, e₂])
  refine ⟨integrable_conj (i₁.sub i₂), Complex.continuous_conj.measurable.comp (m₁.sub m₂),
    hsupp s₁ s₂, fun i => ⟨integrable_conj ((g₁ i).1.sub (g₂ i).1),
      Complex.continuous_conj.measurable.comp ((g₁ i).2.1.sub (g₂ i).2.1),
      hsupp (g₁ i).2.2 (g₂ i).2.2⟩⟩

/-- **The q-only pair is represented by its own `g`-differences.** -/
theorem stepZeroRep_qOnly {P₁ P₂ : MagPot} (h0 : Integrable fun x => P₁.g0 x - P₂.g0 x)
    (hg : ∀ j, Integrable fun x => P₁.g j x - P₂.g j x) :
    StepZeroRep (qOnly P₁) (qOnly P₂) (fun x => P₁.g0 x - P₂.g0 x)
      (fun j x => P₁.g j x - P₂.g j x) := by
  refine ⟨h0, hg, fun u v => ?_⟩
  have e : stepZeroD0 (qOnly P₁) (qOnly P₂) = fun x => P₁.g0 x - P₂.g0 x := by
    funext x; simp [stepZeroD0, qOnly]
  rw [e]; rfl

theorem slobNorm_qOnly_A (s : ℝ) (P₁ P₂ : MagPot) (j : Fin 3) :
    slobNorm s (fun x => ((qOnly P₁).A j x : ℂ) - (qOnly P₂).A j x) = 0 := by
  have e : (fun x => ((qOnly P₁).A j x : ℂ) - (qOnly P₂).A j x) = fun _ => (0 : ℂ) := by
    funext x; simp [qOnly]
  rw [e]; exact UnboundedMagneticA1Wire2_3D.slobNorm_zero s

/-- **The A-only pair, represented through the radius-`R` A² representation.** -/
theorem stepZeroRep_aOnly {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) {r t : ℝ} (hr : 3 / 2 < r)
    (hr3 : r < 3) (ht : 0 < t) (htr : t < 2 - 3 / r) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {P₁ P₂ : MagPot}, Measurable (a2Sq P₁ P₂) →
      MemLp (a2Sq P₁ P₂) (ENNReal.ofReal r) volume →
      (∀ x, x ∉ closedBall (0 : R3) R → a2Sq P₁ P₂ x = 0) → Integrable (a2Sq P₁ P₂) →
      StepZeroRep (aOnly P₁) (aOnly P₂) (repD0R hR0 hR1 (aOnly P₁) (aOnly P₂))
        (repDR hR0 hR1 (aOnly P₁) (aOnly P₂)) ∧
      slobNorm t (repD0R hR0 hR1 (aOnly P₁) (aOnly P₂)) ≤
        C * eLpNorm (a2Sq P₁ P₂) (ENNReal.ofReal r) volume ∧
      ∀ j, slobNorm t (repDR hR0 hR1 (aOnly P₁) (aOnly P₂) j) ≤
        C * eLpNorm (a2Sq P₁ P₂) (ENNReal.ofReal r) volume := by
  obtain ⟨C, hC, h⟩ := stepZeroRep_a2R hR0 hR1 hr hr3 ht htr
  refine ⟨C, hC, fun {P₁ P₂} hm hr' h0 hi => ?_⟩
  have hz : (fun x => (aOnly P₁).g0 x - (aOnly P₂).g0 x) = fun _ => (0 : ℂ) := by
    funext x; simp [aOnly]
  have hzj : ∀ j, (fun x => (aOnly P₁).g j x - (aOnly P₂).g j x) = fun _ => (0 : ℂ) := by
    intro j; funext x; simp [aOnly]
  obtain ⟨h1, h2, h3⟩ := h (P₁ := aOnly P₁) (P₂ := aOnly P₂) hm hr' h0 hi
    (by rw [hz]; exact integrable_zero _ _ _) (fun j => by rw [hzj]; exact integrable_zero _ _ _)
    (by rw [hz]; exact measurable_const) (fun j => by rw [hzj]; exact measurable_const)
  have ha : a2Sq (aOnly P₁) (aOnly P₂) = a2Sq P₁ P₂ := rfl
  rw [ha] at h2 h3
  refine ⟨h1, ?_, fun j => ?_⟩
  · simpa [hz, UnboundedMagneticA1Wire2_3D.slobNorm_zero] using h2
  · simpa [hzj, UnboundedMagneticA1Wire2_3D.slobNorm_zero] using h3 j

end MathlibExt.Analysis.Scattering.UnboundedMagneticQRateReps3D
