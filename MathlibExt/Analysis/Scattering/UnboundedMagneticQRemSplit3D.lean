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
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroIdent3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBoth3D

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

/-- `sGrad` only sees a neighbourhood. -/
theorem sGrad_eq_of_eqOn {w w' : 𝓢(R3, ℂ)} {R' : ℝ} (hww : ∀ x ∈ ball (0 : R3) R', w' x = w x)
    (j : Fin 3) {x : R3} (hx : x ∈ ball (0 : R3) R') : sGrad w' j x = sGrad w j x := by
  simp only [sGrad, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hev : (⇑w' : R3 → ℂ) =ᶠ[nhds x] ⇑w :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => hww y hy
  rw [hev.fderiv_eq]

/-- **Locality of the q source functional.** -/
theorem srcQ_eq_of_eqOn {P : MagPot} {R : ℝ} (hg0 : ∀ x, R < ‖x‖ → P.g0 x = 0)
    (hg : ∀ j x, R < ‖x‖ → P.g j x = 0) {R' : ℝ} (hRR : R < R') (a : 𝓢(R3, ℂ))
    {w w' : 𝓢(R3, ℂ)} (hww : ∀ x ∈ ball (0 : R3) R', w' x = w x) :
    srcQ P a w' = srcQ P a w := by
  unfold srcQ
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ ball (0 : R3) R'
  · simp only [srcQI, hww x hx, sGrad_eq_of_eqOn hww _ hx]
  · have hR : R < ‖x‖ := lt_of_lt_of_le hRR (by simpa [mem_ball_zero_iff] using hx)
    simp [srcQI, hg0 x hR, hg _ x hR]

theorem qDiffC_g0_eq_zero {P₁ P₂ : MagPot} {R : ℝ} (h₁ : ∀ x, R < ‖x‖ → P₁.g0 x = 0)
    (h₂ : ∀ x, R < ‖x‖ → P₂.g0 x = 0) : ∀ x, R < ‖x‖ → (qDiffC P₁ P₂).g0 x = 0 := fun x hx => by
  simp [qDiffC, h₁ x hx, h₂ x hx]

theorem qDiffC_g_eq_zero {P₁ P₂ : MagPot} {R : ℝ} (h₁ : ∀ j x, R < ‖x‖ → P₁.g j x = 0)
    (h₂ : ∀ j x, R < ‖x‖ → P₂.g j x = 0) : ∀ j x, R < ‖x‖ → (qDiffC P₁ P₂).g j x = 0 :=
  fun j x hx => by simp [qDiffC, h₁ j x hx, h₂ j x hx]

/-- **The q cross term on Schwartz vectors**, from a localized q source bound of the difference
(`habSrcQ_good` on `qDiffC`) and Lemma 6.1 (`habermanLemma61`) for the cut-off `φ`. -/
theorem enorm_qPart_cross_le {P₁ P₂ : MagPot} {R : ℝ} (hR : R < 1)
    (hg0₁ : ∀ x, R < ‖x‖ → P₁.g0 x = 0) (hg₁ : ∀ j x, R < ‖x‖ → P₁.g j x = 0)
    (hg0₂ : ∀ x, R < ‖x‖ → P₂.g0 x = 0) (hg₂ : ∀ j x, R < ‖x‖ → P₂.g j x = 0)
    {θ φ : 𝓢(R3, ℂ)} (hθ : ∀ x ∈ ball (0 : R3) 1, θ x = 1) (hφ : ∀ x ∈ ball (0 : R3) 1, φ x = 1)
    {Cφ : ℝ} (h61 : ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (u v : 𝓢(R3, ℂ)),
      (∀ x, v x = φ x * u x) → habX τ F (1 / 2) v ≤ ENNReal.ofReal Cφ * habXdot τ F (1 / 2) u)
    {τ : ℝ} (hτ : 1 ≤ τ) (F : HabFrame) (a : 𝓢(R3, ℂ)) {X : ℝ≥0∞}
    (hX : ∀ w : 𝓢(R3, ℂ), ‖srcQ (qDiffC P₁ P₂) (schwartzConj a) (schwartzMul θ w)‖ₑ ≤
      X * habX τ F (1 / 2) w ^ (1 / 2 : ℝ)) (v : 𝓢(R3, ℂ)) :
    ‖∫ x, qPart P₁ P₂ a (sGrad a) v (sGrad v) x‖ₑ ≤
      X * ENNReal.ofReal Cφ ^ (1 / 2 : ℝ) * ENNReal.ofReal ‖habEmbedDot τ F v‖ := by
  rw [integral_qPart_eq_srcQ]
  have hloc : srcQ (qDiffC P₁ P₂) (schwartzConj a) (schwartzMul θ (schwartzMul φ v)) =
      srcQ (qDiffC P₁ P₂) (schwartzConj a) v :=
    srcQ_eq_of_eqOn (qDiffC_g0_eq_zero hg0₁ hg0₂) (qDiffC_g_eq_zero hg₁ hg₂) hR _
      fun x hx => by simp only [schwartzMul_apply, hθ x hx, hφ x hx, one_mul]
  rw [← hloc]
  refine (hX _).trans ?_
  have h6 := h61 τ hτ F v (schwartzMul φ v) (schwartzMul_apply φ v)
  have hd : habXdot τ F (1 / 2) v = ENNReal.ofReal (‖habEmbedDot τ F v‖ ^ 2) := by
    rw [sq_norm_habEmbedDot, ENNReal.ofReal_toReal (habXdot_half_lt_top τ F v).ne]
  rw [hd] at h6
  calc X * habX τ F (1 / 2) (schwartzMul φ v) ^ (1 / 2 : ℝ)
      ≤ X * (ENNReal.ofReal Cφ * ENNReal.ofReal (‖habEmbedDot τ F v‖ ^ 2)) ^ (1 / 2 : ℝ) := by
        gcongr
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc]
        congr 1
        rw [ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

theorem qPart_comm (P₁ P₂ : MagPot) (f₁ : R3 → ℂ) (Df₁ : Fin 3 → R3 → ℂ) (f₂ : R3 → ℂ)
    (Df₂ : Fin 3 → R3 → ℂ) (x : R3) : qPart P₁ P₂ f₁ Df₁ f₂ Df₂ x = qPart P₁ P₂ f₂ Df₂ f₁ Df₁ x := by
  simp only [qPart, Fin.sum_univ_three]; ring

theorem norm_le_toReal_of_enorm_le {z : ℂ} {X : ℝ≥0∞} (hX : X ≠ ⊤) {r : ℝ} (hr : 0 ≤ r)
    (h : ‖z‖ₑ ≤ X * ENNReal.ofReal r) : ‖z‖ ≤ X.toReal * r := by
  have h' : ENNReal.ofReal ‖z‖ ≤ ENNReal.ofReal (X.toReal * r) := by
    rw [ofReal_norm, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hX]; exact h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg hr)).1 h'

/-- **The q cross terms in the completion**: `‖B_q (a₁) ψ₂‖ ≤ c₁ ‖ψ₂‖` and
`‖B_q ψ₁ (a₂)‖ ≤ c₂ ‖ψ₁‖`, with `cᵢ = Xᵢ C_φ^{1/2}` from localized q source bounds `Xᵢ` of the
conjugated difference potential. -/
theorem norm_qCross_le {P₁ P₂ : MagPot} {R : ℝ} (hR : R < 1)
    (hg0₁ : ∀ x, R < ‖x‖ → P₁.g0 x = 0) (hg₁ : ∀ j x, R < ‖x‖ → P₁.g j x = 0)
    (hg0₂ : ∀ x, R < ‖x‖ → P₂.g0 x = 0) (hg₂ : ∀ j x, R < ‖x‖ → P₂.g j x = 0)
    {θ φ : 𝓢(R3, ℂ)} (hθ : ∀ x ∈ ball (0 : R3) 1, θ x = 1) (hφ : ∀ x ∈ ball (0 : R3) 1, φ x = 1)
    {Cφ : ℝ} (h61 : ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (u v : 𝓢(R3, ℂ)),
      (∀ x, v x = φ x * u x) → habX τ F (1 / 2) v ≤ ENNReal.ofReal Cφ * habXdot τ F (1 / 2) u)
    {τ : ℝ} (hτ : 1 ≤ τ) (F : HabFrame)
    {Bq : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ}
    (hBq : ∀ u v, Bq (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
      ∫ x, qPart P₁ P₂ u (sGrad u) v (sGrad v) x)
    (a₁ a₂ : 𝓢(R3, ℂ)) {X₁ X₂ : ℝ≥0∞} (hX₁t : X₁ ≠ ⊤) (hX₂t : X₂ ≠ ⊤)
    (hX₁ : ∀ w : 𝓢(R3, ℂ), ‖srcQ (qDiffC P₁ P₂) (schwartzConj a₁) (schwartzMul θ w)‖ₑ ≤
      X₁ * habX τ F.neg (1 / 2) w ^ (1 / 2 : ℝ))
    (hX₂ : ∀ w : 𝓢(R3, ℂ), ‖srcQ (qDiffC P₁ P₂) (schwartzConj a₂) (schwartzMul θ w)‖ₑ ≤
      X₂ * habX τ F (1 / 2) w ^ (1 / 2 : ℝ)) :
    (∀ ψ₂, ‖Bq (habEmbedDot τ F a₁) ψ₂‖ ≤ (X₁ * ENNReal.ofReal Cφ ^ (1 / 2 : ℝ)).toReal * ‖ψ₂‖) ∧
    (∀ ψ₁, ‖Bq ψ₁ (habEmbedDot τ F.neg a₂)‖ ≤ (X₂ * ENNReal.ofReal Cφ ^ (1 / 2 : ℝ)).toReal * ‖ψ₁‖) := by
  have hCt : ENNReal.ofReal Cφ ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  refine ⟨fun ψ₂ => norm_apply_le_of_dense_right Bq _ (fun v => ?_) ψ₂,
    fun ψ₁ => norm_apply_le_of_dense_left Bq _ (fun u => ?_) ψ₁⟩
  · rw [hBq]
    exact norm_le_toReal_of_enorm_le (ENNReal.mul_ne_top hX₁t hCt) (norm_nonneg _)
      (enorm_qPart_cross_le hR hg0₁ hg₁ hg0₂ hg₂ hθ hφ h61 hτ F.neg a₁ hX₁ v)
  · rw [hBq, integral_congr_ae (Eventually.of_forall fun x => qPart_comm P₁ P₂ _ _ _ _ x)]
    exact norm_le_toReal_of_enorm_le (ENNReal.mul_ne_top hX₂t hCt) (norm_nonneg _)
      (enorm_qPart_cross_le hR hg0₁ hg₁ hg0₂ hg₂ hθ hφ h61 hτ F a₂ hX₂ u)

section ofRem
variable {P₁ P₂ : MagPot} {R₀ τ : ℝ}

/-- `enorm_qHat_le_frame` with the Step 0 remainder bound `E` as a hypothesis (generated by ms9/gen/mkq_ofrem.py). -/
theorem enorm_qHat_le_frame_of_rem {ε₀ s t M δ : ℝ} (hc₁ : HabMagClass ε₀ s t M P₁)
    (hc₂ : HabMagClass ε₀ s t M P₂) (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀) (hR : R₀ < 1)
    (hA₁ : ∀ j, MemLp (fun x => (P₁.A j x : ℂ)) 3 μB)
    (hA₂ : ∀ j, MemLp (fun x => (P₂.A j x : ℂ)) 3 μB)
    (hg0₁ : MemLp P₁.g0 3 μB) (hg₁ : ∀ j, MemLp (P₁.g j) 3 μB)
    (hg0₂ : MemLp P₂.g0 3 μB) (hg₂ : ∀ j, MemLp (P₂.g j) 3 μB)
    (hδ : MagDataErrLe P₁ P₂ δ) (hτ : 1 ≤ τ) (U : Rot)
    {Φ₁ : HabXDotSp τ (rotHabFrame U) → R3 → ℂ}
    {DΦ₁ : R3 → HabXDotSp τ (rotHabFrame U) → R3 → ℂ}
    {Φ₂ : HabXDotSp τ (rotHabFrame U).neg → R3 → ℂ}
    {DΦ₂ : R3 → HabXDotSp τ (rotHabFrame U).neg → R3 → ℂ}
    (hR₁ : HabRealise6 τ (rotHabFrame U) Φ₁ DΦ₁) (hR₂ : HabRealise6 τ (rotHabFrame U).neg Φ₂ DΦ₂)
    (a₁ a₂ : 𝓢(R3, ℂ)) (ψ₁ : HabXDotSp τ (rotHabFrame U)) (ψ₂ : HabXDotSp τ (rotHabFrame U).neg)
    (hu₁ : IsMagSolB P₁ (cgoU τ (rotHabFrame U) (cgoF Φ₁ a₁ ψ₁))
      (cgoG τ (rotHabFrame U) (cgoF Φ₁ a₁ ψ₁) (cgoDF DΦ₁ a₁ ψ₁)))
    (hu₂ : IsMagSolB P₂.negA (cgoU τ (rotHabFrame U).neg (cgoF Φ₂ a₂ ψ₂))
      (cgoG τ (rotHabFrame U).neg (cgoF Φ₂ a₂ ψ₂) (cgoDF DΦ₂ a₂ ψ₂)))
    (k : R3) {w : R3 → ℂ} {Dw : Fin 3 → R3 → ℂ}
    (hf : ∀ x, a₁ x * a₂ x = planeW k x * (1 + w x))
    (hD : ∀ j x, sGrad a₁ j x * a₂ x + a₁ x * sGrad a₂ j x =
      planeW k x * (Dw j x - 2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ) * (1 + w x)))
    (hw : AEStronglyMeasurable w μB) (hDw : ∀ j, AEStronglyMeasurable (Dw j) μB)
    (hwf : eLpNorm w (3 / 2) μB ≠ ⊤) (hDwf : ∀ j, eLpNorm (Dw j) (3 / 2) μB ≠ ⊤) {E : ℝ}
    (hE : ‖(∫ x, stepZeroIntegrand P₁ P₂ (cgoF Φ₁ a₁ ψ₁) (cgoDF DΦ₁ a₁ ψ₁) (cgoF Φ₂ a₂ ψ₂)
        (cgoDF DΦ₂ a₂ ψ₂) x ∂μB) - ∫ x, stepZeroIntegrand P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x ∂μB‖ ≤ E) :
    ‖qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k‖ₑ ≤
      (eLpNorm (g0Diff P₁ P₂) 3 μB * eLpNorm w (3 / 2) μB +
        ∑ j, (eLpNorm (gDiff P₁ P₂ j) 3 μB * eLpNorm (Dw j) (3 / 2) μB +
          ENNReal.ofReal (2 * Real.pi * ‖k j‖) *
            (eLpNorm (gDiff P₁ P₂ j) 3 μB * eLpNorm w (3 / 2) μB))) +
      ENNReal.ofReal (δ * h1NormB (cgoU τ (rotHabFrame U) (cgoF Φ₁ a₁ ψ₁))
            (cgoG τ (rotHabFrame U) (cgoF Φ₁ a₁ ψ₁) (cgoDF DΦ₁ a₁ ψ₁)) *
          h1NormB (cgoU τ (rotHabFrame U).neg (cgoF Φ₂ a₂ ψ₂))
            (cgoG τ (rotHabFrame U).neg (cgoF Φ₂ a₂ ψ₂) (cgoDF DΦ₂ a₂ ψ₂)) +
        2 * τ * ‖∫ x, jDot U (potDiff P₁ P₂) x * (cgoF Φ₁ a₁ ψ₁ x * cgoF Φ₂ a₂ ψ₂ x) ∂μB‖ +
        ‖∫ x, magPart P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x ∂μB‖ +
        E) := by
  have hτ0 : 0 < τ := by linarith
  have h₁ := magCoeff_qOnly hP₁
  have h₂ := magCoeff_qOnly hP₂
  set f₁ := cgoF Φ₁ a₁ ψ₁
  set f₂ := cgoF Φ₂ a₂ ψ₂
  set Df₁ := cgoDF DΦ₁ a₁ ψ₁
  set Df₂ := cgoDF DΦ₂ a₂ ψ₂
  -- the amplitude pieces
  obtain ⟨hqa, hma⟩ := integrable_magPart_of (μ := μB)
    (integrable_stepZeroIntegrand hP₁.magIntCoeff hP₂.magIntCoeff a₁ a₂).integrableOn
    (integrable_stepZeroIntegrand h₁.magIntCoeff h₂.magIntCoeff a₁ a₂).integrableOn
  -- the full pieces
  have hsplit := integral_stepZero_cgoF_split hR₁ hR₂ hP₁ hP₂ a₁ a₂ ψ₁ ψ₂
  obtain ⟨hqf, hmf⟩ := integrable_magPart_of (μ := μB) hsplit.1.integrableOn
    (integral_stepZero_cgoF_split hR₁ hR₂ h₁ h₂ a₁ a₂ ψ₁ ψ₂).1.integrableOn
  have hg3 : MemLp (jDot U (potDiff P₁ P₂)) 3 μB := (memLp_jDot hP₁ hP₂ U le_rfl).restrict _
  have ha₁6 : MemLp (⇑a₁) 6 μB := (a₁.memLp 6 volume).restrict _
  have hw₁ := memLp_Phi_μB hR₁ ψ₁
  have hw₂ := memLp_Phi_μB hR₂ ψ₂
  have hf₁6 : MemLp f₁ 6 μB := ha₁6.add hw₁.2
  have hf₂2 : MemLp f₂ 2 μB := (((a₂.memLp 2 volume).restrict _).add hw₂.1)
  have hm : Integrable (fun x => jDot U (potDiff P₁ P₂) x * (f₁ x * f₂ x)) μB :=
    (integrable_mul3 hg3 hf₁6 hf₂2).congr (Eventually.of_forall fun x => by dsimp only; ring)
  have hQ := habQ_identity P₁ P₂ τ U hm hmf hqf
  -- s(f) − s(a)
  have es := hE
  have hX := norm_stepZero_le hA₁ hA₂ hg0₁ hg₁ hg0₂ hg₂ hδ hu₁ hu₂
  -- the identity for ∫_B qPart(a)
  set Ia := ∫ x, qPart P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x ∂μB
  set Ma := ∫ x, magPart P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x ∂μB
  set Sa := ∫ x, stepZeroIntegrand P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x ∂μB
  set Sf := ∫ x, stepZeroIntegrand P₁ P₂ f₁ Df₁ f₂ Df₂ x ∂μB
  set SC := ∫ x, stepZeroIntegrand P₁ P₂ (cgoU τ (rotHabFrame U) f₁) (cgoG τ (rotHabFrame U) f₁ Df₁)
    (cgoU τ (rotHabFrame U).neg f₂) (cgoG τ (rotHabFrame U).neg f₂ Df₂) x ∂μB
  set J := ∫ x, jDot U (potDiff P₁ P₂) x * (f₁ x * f₂ x) ∂μB
  have eSa : Sa = Ma + Ia := integral_s_eq hqa hma
  have eSf : Sf = (∫ x, magPart P₁ P₂ f₁ Df₁ f₂ Df₂ x ∂μB) +
      ∫ x, qPart P₁ P₂ f₁ Df₁ f₂ Df₂ x ∂μB := integral_s_eq hqf hmf
  have eIa : Ia = SC + 2 * Complex.I * τ * J - (Sf - Sa) - Ma := by
    rw [eSf, hQ, eSa]; ring
  have hIa : ‖Ia‖ ≤ δ * h1NormB (cgoU τ (rotHabFrame U) f₁) (cgoG τ (rotHabFrame U) f₁ Df₁) *
        h1NormB (cgoU τ (rotHabFrame U).neg f₂) (cgoG τ (rotHabFrame U).neg f₂ Df₂) + 2 * τ * ‖J‖ + ‖Ma‖ +
      E := by
    have hn : ‖2 * Complex.I * (τ : ℂ) * J‖ = 2 * τ * ‖J‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hτ0]; ring
    rw [eIa]
    have t1 := norm_sub_le (SC + 2 * Complex.I * τ * J - (Sf - Sa)) Ma
    have t2 := norm_sub_le (SC + 2 * Complex.I * τ * J) (Sf - Sa)
    have t3 := norm_add_le SC (2 * Complex.I * τ * J)
    linarith [hX, es, hn]
  -- the phase step
  have hph := enorm_integral_qPart_sub_qHat_le hc₁ hc₂ k (f₁ := ⇑a₁) (f₂ := ⇑a₂)
    (Df₁ := sGrad a₁) (Df₂ := sGrad a₂) hf hD hw hDw hwf hDwf
  have htri : ‖qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k‖ₑ ≤
      ‖Ia - qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k‖ₑ + ‖Ia‖ₑ := by
    have e : qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k =
        Ia - (Ia - qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k) := by ring
    calc ‖qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k‖ₑ
        = ‖Ia - (Ia - qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k)‖ₑ := by rw [← e]
      _ ≤ ‖Ia‖ₑ + ‖Ia - qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k‖ₑ := enorm_sub_le
      _ = _ := add_comm _ _
  refine htri.trans (add_le_add hph ?_)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hIa

theorem magIntCoeff_aOnly {P : MagPot} (h : MagIntCoeff P) : MagIntCoeff (aOnly P) where
  A := h.A
  A2 := h.A2
  g0 := integrable_zero _ _ _
  g := fun _ => integrable_zero _ _ _

/-- **The split Step 0 remainder.** With `B_A` the form of the A-only potentials and `B_q` the
q-form, the remainder is bounded by `‖B_A‖` on all three pieces, the two q cross terms through
their own constants `c₁ c₂`, and `‖B_q‖` on the `ψψ` piece only. -/
theorem norm_stepZero_rem_split_le {F : HabFrame} {Φ₁ : HabXDotSp τ F → R3 → ℂ}
    {DΦ₁ : R3 → HabXDotSp τ F → R3 → ℂ} {Φ₂ : HabXDotSp τ F.neg → R3 → ℂ}
    {DΦ₂ : R3 → HabXDotSp τ F.neg → R3 → ℂ}
    (hR₁ : HabRealise6 τ F Φ₁ DΦ₁) (hR₂ : HabRealise6 τ F.neg Φ₂ DΦ₂)
    (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀) (hR : R₀ < 1)
    {BA Bq : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ}
    (hBA : ∀ u v, BA (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
      ∫ x, stepZeroIntegrand (aOnly P₁) (aOnly P₂) u (sGrad u) v (sGrad v) x)
    (hBq : ∀ u v, Bq (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
      ∫ x, qPart P₁ P₂ u (sGrad u) v (sGrad v) x)
    (a₁ a₂ : 𝓢(R3, ℂ)) {c₁ c₂ : ℝ}
    (h₁ : ∀ ψ₂, ‖Bq (habEmbedDot τ F a₁) ψ₂‖ ≤ c₁ * ‖ψ₂‖)
    (h₂ : ∀ ψ₁, ‖Bq ψ₁ (habEmbedDot τ F.neg a₂)‖ ≤ c₂ * ‖ψ₁‖)
    (ψ₁ : HabXDotSp τ F) (ψ₂ : HabXDotSp τ F.neg) :
    ‖(∫ x, stepZeroIntegrand P₁ P₂ (cgoF Φ₁ a₁ ψ₁) (cgoDF DΦ₁ a₁ ψ₁) (cgoF Φ₂ a₂ ψ₂)
        (cgoDF DΦ₂ a₂ ψ₂) x ∂μB) - ∫ x, stepZeroIntegrand P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x ∂μB‖ ≤
      ‖BA‖ * (Real.sqrt ((1 + 4 * |τ|) * (ampM a₁).toReal) * ‖ψ₂‖ +
        ‖ψ₁‖ * Real.sqrt ((1 + 4 * |τ|) * (ampM a₂).toReal) + ‖ψ₁‖ * ‖ψ₂‖) +
      (c₁ * ‖ψ₂‖ + c₂ * ‖ψ₁‖ + ‖Bq‖ * ‖ψ₁‖ * ‖ψ₂‖) := by
  have hB : ∀ u v, (BA + Bq) (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
      ∫ x, stepZeroIntegrand P₁ P₂ u (sGrad u) v (sGrad v) x := fun u v => by
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, hBA, hBq,
      ← integral_stepZero_qOnly P₁ P₂ volume, ← integral_add
        (integrable_stepZeroIntegrand (magIntCoeff_aOnly hP₁.magIntCoeff)
          (magIntCoeff_aOnly hP₂.magIntCoeff) u v)
        (integrable_stepZeroIntegrand (magIntCoeff_qOnly hP₁.magIntCoeff)
          (magIntCoeff_qOnly hP₂.magIntCoeff) u v)]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      (stepZeroIntegrand_eq_aOnly_add_qOnly P₁ P₂ _ _ _ _ x).symm)
  rw [integral_μB_stepZero hP₁ hP₂ hR, integral_μB_stepZero hP₁ hP₂ hR,
    (integral_stepZero_cgoF_split hR₁ hR₂ hP₁ hP₂ a₁ a₂ ψ₁ ψ₂).2]
  have e1 := stepZero_identity_left hR₂ hP₁ hP₂ hB a₁ ψ₂
  have e2 : (∫ x, stepZeroIntegrand P₁ P₂ (Φ₁ ψ₁) (fun j => DΦ₁ (unitE j) ψ₁) a₂ (sGrad a₂) x) =
      (BA + Bq) ψ₁ (habEmbedDot τ F.neg a₂) := by
    rw [stepZero_identity_both hR₁ hR₂ hP₁ hP₂ hB ψ₁ (habEmbedDot τ F.neg a₂)]
    refine integral_congr_ae ?_
    filter_upwards [hR₂.1 a₂, hR₂.2.1 (unitE 0) a₂, hR₂.2.1 (unitE 1) a₂,
      hR₂.2.1 (unitE 2) a₂] with x h0 h1 h2 h3
    simp only [stepZeroIntegrand, Fin.sum_univ_three, h0, h1, h2, h3, sGrad]
  have e3 := stepZero_identity_both hR₁ hR₂ hP₁ hP₂ hB ψ₁ ψ₂
  have hs4 : ∀ a b c d : ℂ, a + b + c + d - a = b + c + d := fun _ _ _ _ => by ring
  rw [hs4, ← e1, e2, ← e3]
  simp only [ContinuousLinearMap.add_apply]
  have k1 : ‖BA (habEmbedDot τ F a₁) ψ₂‖ ≤
      ‖BA‖ * Real.sqrt ((1 + 4 * |τ|) * (ampM a₁).toReal) * ‖ψ₂‖ := by
    refine (BA.le_opNorm₂ _ _).trans ?_
    gcongr
    exact norm_habEmbedDot_le_ampM τ F a₁
  have k2 : ‖BA ψ₁ (habEmbedDot τ F.neg a₂)‖ ≤
      ‖BA‖ * ‖ψ₁‖ * Real.sqrt ((1 + 4 * |τ|) * (ampM a₂).toReal) := by
    refine (BA.le_opNorm₂ _ _).trans ?_
    gcongr
    exact norm_habEmbedDot_le_ampM τ F.neg a₂
  have k3 := BA.le_opNorm₂ ψ₁ ψ₂
  have q3 := Bq.le_opNorm₂ ψ₁ ψ₂
  have q1 := h₁ ψ₂
  have q2 := h₂ ψ₁
  have t1 := norm_add₃_le (a := BA (habEmbedDot τ F a₁) ψ₂ + Bq (habEmbedDot τ F a₁) ψ₂)
    (b := BA ψ₁ (habEmbedDot τ F.neg a₂) + Bq ψ₁ (habEmbedDot τ F.neg a₂)) (c := BA ψ₁ ψ₂ + Bq ψ₁ ψ₂)
  have t2 := norm_add_le (BA (habEmbedDot τ F a₁) ψ₂) (Bq (habEmbedDot τ F a₁) ψ₂)
  have t3 := norm_add_le (BA ψ₁ (habEmbedDot τ F.neg a₂)) (Bq ψ₁ (habEmbedDot τ F.neg a₂))
  have t4 := norm_add_le (BA ψ₁ ψ₂) (Bq ψ₁ ψ₂)
  nlinarith [norm_nonneg BA]

end ofRem

end MathlibExt.Analysis.Scattering.UnboundedMagneticQRemSplit3D
