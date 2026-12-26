/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticQBlockR3D

/-!
# Splitting the Step 0 remainder of the q step (row q3, ms9/Q_EXPONENTS.md)

The q bound must not pay `√τ` for the amplitude in the `q`-difference cross terms. Here:
* `stepZeroIntegrand_eq_aOnly_add_qOnly`: Step 0 = (magnetic pair `aOnly`) + (q pair `qOnly`);
* `norm_apply_le_of_dense_right/left`: a bound of a bounded bilinear form on Schwartz vectors
  extends to the completion;
* `integral_qPart_eq_srcQ`: the q cross term `∫ qPart(a, v)` is the q source functional of the
  difference potential `qDiffC P₁ P₂ = ⟨0, conj (g₀₁ − g₀₂), conj (g₁ − g₂)⟩` at `conj a`, so
  `habSrcQ_good` bounds it by `S_q · ampNorm · ‖v‖`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQRemSplit3D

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
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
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
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQRate3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAWiring3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAClassFacts3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPlane3D
open MeasureTheory
open scoped ENNReal
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseHolder3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseExp3D
open MeasureTheory Filter
open scoped SchwartzMap ENNReal LineDeriv FourierTransform
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticDataTerm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroAmp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJBound3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJFrame3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJForm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQRem3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQFrame3D
open scoped SchwartzMap ENNReal LineDeriv FourierTransform ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticQFrameW3D
open MeasureTheory Filter Metric
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticTwist3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcLoc3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCutPhi3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJGood3D
open scoped ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticQGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticClassR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJUnif3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1BlockRepR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQChainR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQGood2_3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseHolderR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseBall3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseSize3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D

open MathlibExt.Analysis.Scattering.UnboundedMagneticQBlockR3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The potential with its `q` part switched off. -/
def aOnly (P : MagPot) : MagPot := ⟨P.A, fun _ => 0, fun _ _ => 0⟩

/-- The conjugated `q`-difference potential. -/
def qDiffC (P₁ P₂ : MagPot) : MagPot :=
  ⟨fun _ _ => 0, fun x => conj (P₁.g0 x - P₂.g0 x), fun j x => conj (P₁.g j x - P₂.g j x)⟩

theorem stepZeroIntegrand_eq_aOnly_add_qOnly (P₁ P₂ : MagPot) (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ)
    (v : R3 → ℂ) (H : Fin 3 → R3 → ℂ) (x : R3) :
    stepZeroIntegrand P₁ P₂ u G v H x =
      stepZeroIntegrand (aOnly P₁) (aOnly P₂) u G v H x +
        stepZeroIntegrand (qOnly P₁) (qOnly P₂) u G v H x := by
  simp only [stepZeroIntegrand, aOnly, qOnly, Fin.sum_univ_three, Complex.ofReal_zero]
  ring

theorem qPart_eq_srcQI (P₁ P₂ : MagPot) (a v : 𝓢(R3, ℂ)) (x : R3) :
    qPart P₁ P₂ a (sGrad a) v (sGrad v) x = srcQI (qDiffC P₁ P₂) v (schwartzConj (schwartzConj a)) x := by
  have hcc : schwartzConj (schwartzConj a) = a := by ext y; simp [schwartzConj_apply]
  rw [hcc]
  simp only [qPart, srcQI, qDiffC, Complex.conj_conj, Fin.sum_univ_three]
  ring

/-- **The q cross term is a q source functional** (of the conjugated difference, at `conj a`). -/
theorem integral_qPart_eq_srcQ (P₁ P₂ : MagPot) (a v : 𝓢(R3, ℂ)) :
    ∫ x, qPart P₁ P₂ a (sGrad a) v (sGrad v) x = srcQ (qDiffC P₁ P₂) (schwartzConj a) v := by
  unfold srcQ
  exact integral_congr_ae (Eventually.of_forall fun x => qPart_eq_srcQI P₁ P₂ a v x)

/-- A bound of `B x` on the Schwartz vectors extends to the completion. -/
theorem norm_apply_le_of_dense_right {τ : ℝ} {F : HabFrame}
    (B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ) (x : HabXDotSp τ F) {c : ℝ}
    (h : ∀ v : 𝓢(R3, ℂ), ‖B x (habEmbedDot τ F.neg v)‖ ≤ c * ‖habEmbedDot τ F.neg v‖)
    (y : HabXDotSp τ F.neg) : ‖B x y‖ ≤ c * ‖y‖ := by
  have hc : IsClosed {y : HabXDotSp τ F.neg | ‖B x y‖ ≤ c * ‖y‖} :=
    isClosed_le ((B x).continuous.norm) (continuous_const.mul continuous_norm)
  exact (denseRange_habEmbedDot τ F.neg).induction_on (p := fun y => ‖B x y‖ ≤ c * ‖y‖) y hc h

theorem norm_apply_le_of_dense_left {τ : ℝ} {F : HabFrame}
    (B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ) (y : HabXDotSp τ F.neg) {c : ℝ}
    (h : ∀ u : 𝓢(R3, ℂ), ‖B (habEmbedDot τ F u) y‖ ≤ c * ‖habEmbedDot τ F u‖)
    (x : HabXDotSp τ F) : ‖B x y‖ ≤ c * ‖x‖ := by
  have hc : IsClosed {x : HabXDotSp τ F | ‖B x y‖ ≤ c * ‖x‖} :=
    isClosed_le ((B.flip y).continuous.norm) (continuous_const.mul continuous_norm)
  exact (denseRange_habEmbedDot τ F).induction_on (p := fun x => ‖B x y‖ ≤ c * ‖x‖) x hc h

end MathlibExt.Analysis.Scattering.UnboundedMagneticQRemSplit3D
