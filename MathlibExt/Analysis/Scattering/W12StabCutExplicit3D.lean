/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module


public import MathlibExt.Analysis.Scattering.W12StabClosed3D
public import MathlibExt.Analysis.Scattering.W12StabExample3D
/-!
# Rough `W^{1,2}` Calderón stability: explicit cut, ellipticity, and the example (SB6d)

`W12StabClosed3D.stability_w12_closed` still takes cuts `IsCut (molChi T (habF γ_j)) N_j` and the
box ellipticity of `isoMat3 (expW (habF γ_j))` as hypotheses. Here both are discharged:

* `cutN`, `isCut_molChi` (R1): `χ_T = e^{-H_T}` is a cut with the explicit bound
  `N(B, T) = e^B · max 1 (B κ T)` whenever `|h| ≤ B` and `T ≥ 1` (`κ = molKap`), so `N_j` is an
  explicit function of `T`.
* `expW_habF_eq`, `isMeasurableAnisoElliptic_habW12` (R2): `expW (habF γ) = γ`, hence the box
  ellipticity with `c_min = min c₁ c₂`, `C_max = max C₁ C₂`.
* `stability_w12_closed_explicit`: `stability_w12_closed` with `N_j = cutN K T`; the only
  hypothesis about the data is `HasWeakDtNDistLe … δ`.
* `stability_w12_example_closed` (R5): the pair `γ₁ = 1`, `γ₂ = β` (rough, not Lipschitz,
  `≠ 1` on a set of positive measure) with no data-error hypothesis: the only input is the
  `δ`-closeness of the two weak Dirichlet-to-Neumann maps.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12StabCutExplicit3D

open Filter Set Metric Topology
open MathlibExt.Analysis.InnerProductSpace.HSCalculus
open MathlibExt.Analysis.InnerProductSpace.HSRankBound
open MathlibExt.Analysis.InnerProductSpace.PositiveTailInverse
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxCutoffMul3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D (unitE)
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.HabermanW13DtNLink3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.W12AdjointFrame3D
open MathlibExt.Analysis.Scattering.W12CalderonCapstone3D
open MathlibExt.Analysis.Scattering.W12CompressedTrace3D
open MathlibExt.Analysis.Scattering.W12CompressionAlgebra
open MathlibExt.Analysis.Scattering.W12CompressionW12Inst3D
open MathlibExt.Analysis.Scattering.W12ConvolutionFinal3D
open MathlibExt.Analysis.Scattering.W12FTKernel3D
open MathlibExt.Analysis.Scattering.W12FTWindow3D
open MathlibExt.Analysis.Scattering.W12FrameBound3D
open MathlibExt.Analysis.Scattering.W12FrameInstance3D
open MathlibExt.Analysis.Scattering.W12FreeKernel3D
open MathlibExt.Analysis.Scattering.W12FreeKernelSymbol3D
open MathlibExt.Analysis.Scattering.W12FreeQRankOne3D
open MathlibExt.Analysis.Scattering.W12HighCoercive3D
open MathlibExt.Analysis.Scattering.W12LogRatioTest3D
open MathlibExt.Analysis.Scattering.W12LowPiecesHS3D
open MathlibExt.Analysis.Scattering.W12MollifiedFamily3D
open MathlibExt.Analysis.Scattering.W12MollifiedGrad3D
open MathlibExt.Analysis.Scattering.W12MollifiedIdentity3D
open MathlibExt.Analysis.Scattering.W12MollifiedL2Limit3D
open MathlibExt.Analysis.Scattering.W12MollifiedLimits3D
open MathlibExt.Analysis.Scattering.W12MollifiedRate3D
open MathlibExt.Analysis.Scattering.W12MollifiedRates3D
open MathlibExt.Analysis.Scattering.W12PairingExpand3D
open MathlibExt.Analysis.Scattering.W12PairingIdentity3D
open MathlibExt.Analysis.Scattering.W12PairingOps3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.Scattering.W12PointMassTrace3D
open MathlibExt.Analysis.Scattering.W12RefOpBound3D
open MathlibExt.Analysis.Scattering.W12RefPiecesHS3D
open MathlibExt.Analysis.Scattering.W12ReferenceOp3D
open MathlibExt.Analysis.Scattering.W12RotationRecover3D
open MathlibExt.Analysis.Scattering.W12SourceBound3D
open MathlibExt.Analysis.Scattering.W12SourceColumns3D
open MathlibExt.Analysis.Scattering.W12SourceFourier3D
open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12SourceTailSplit3D
open MathlibExt.Analysis.Scattering.W12TailHS3D
open MathlibExt.Analysis.Scattering.W12TailInverse3D
open MathlibExt.Analysis.Scattering.W12TraceAverage3D
open MathlibExt.Analysis.Scattering.W12TraceBound3D
open MathlibExt.Analysis.Scattering.W12TraceDecayAssembly3D
open MathlibExt.Analysis.Scattering.W12TraceDecayRates3D
open MathlibExt.Analysis.Scattering.W12TraceIdentity3D
open MathlibExt.Analysis.Scattering.W12TraceSplit3D
open MathlibExt.Analysis.Scattering.W12UniformConstants3D
open MathlibExt.Analysis.Scattering.W12WindowLemma3D
open MathlibExt.Analysis.Scattering.W12WindowMajorant3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open MeasureTheory Filter
open MeasureTheory Filter Set Metric Real Topology
open MeasureTheory Filter Set Metric Topology
open MeasureTheory Real FourierTransform ContinuousLinearMap RCLike SchwartzMap LineDeriv
open scoped ENNReal _root_.InnerProductSpace
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate SchwartzMap
open MathlibExt.Analysis.Scattering.W12StabKernelRate3D
open MathlibExt.Analysis.Scattering.W12StabRank3D
open MathlibExt.Analysis.Scattering.W12StabGamma3D
open MathlibExt.Analysis.Scattering.W12StabFrameErr3D
open scoped NNReal
open MathlibExt.Analysis.Scattering.W12StabRate3D
open MathlibExt.Analysis.Scattering.W12StabEnergy3D
open MathlibExt.Analysis.Scattering.W12StabEnergyBound3D
open MathlibExt.Analysis.Scattering.W12StabSmoothing3D
open MathlibExt.Analysis.Scattering.W12RotationQuant3D
open MathlibExt.Analysis.Scattering.W12RotationLimit3D
open MathlibExt.Analysis.Scattering.W12StabKernel3D
open MathlibExt.Analysis.Scattering.W12RotationTest3D
open Filter Set
open MathlibExt.Analysis.Scattering.W12StabTraceErr3D
open MathlibExt.Analysis.Scattering.W12StabJetBessel3D
open MathlibExt.Analysis.Scattering.W12StabJetMul3D
open MathlibExt.Analysis.Scattering.W12StabBoxRealise3D
open MathlibExt.Analysis.Scattering.W12StabPairingErr3D
open MathlibExt.Analysis.Scattering.W12StabDataError3D
open MathlibExt.Analysis.Scattering.W12StabSizes3D
open MathlibExt.Analysis.Scattering.W12StabFrameData3D
open MathlibExt.Analysis.Scattering.W12StabFinal3D
open MathlibExt.Analysis.Scattering.W12StabFrameAvg3D
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal _root_.InnerProductSpace
open MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D
open MathlibExt.Analysis.Scattering.W12LogRatioTest3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open MathlibExt.Analysis.Scattering.HabermanBrownProduct3D
open MathlibExt.Analysis.Scattering.RoughJumpWitness3D
open MathlibExt.Analysis.Scattering.W12StabEnergy3D
open MathlibExt.Analysis.Scattering.W12StabFrameErr3D
open MathlibExt.Analysis.Scattering.W12TraceDecayAssembly3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.W12WindowLemma3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.W12StabFinal3D
open MathlibExt.Analysis.Scattering.W12StabRate3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.W12FrameBound3D
open MathlibExt.Analysis.Scattering.W12RefPiecesHS3D
open MathlibExt.Analysis.Scattering.W12StabClosed3D
open MathlibExt.Analysis.Scattering.W12StabExample3D
open MathlibExt.Analysis.Scattering.W12UniformConstants3D
open MathlibExt.Analysis.Scattering.W12MollifiedGrad3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## R1: the explicit cut bound -/

/-- The explicit cut bound `N(B, T) = e^B · max 1 (B κ T)`. -/
def cutN (B T : ℝ) : ℝ := Real.exp B * max 1 (B * molKap * T)

theorem cutN_nonneg (B T : ℝ) : 0 ≤ cutN B T :=
  mul_nonneg (Real.exp_pos B).le (le_max_of_le_left zero_le_one)

/-- **`χ_T = e^{-H_T}` is a cut with the explicit bound `cutN B T`** (`|h| ≤ B`, `T ≥ 1`). -/
theorem isCut_molChi {T : ℝ} (hT : 1 ≤ T) {h : R3 → ℝ} {B : ℝ} (hh : LocallyIntegrable h)
    (hB : ∀ x, |h x| ≤ B) : IsCut (molChi T h) (cutN B T) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hchi : ∀ x, |molChi T h x| ≤ Real.exp B := fun x => by
    rw [abs_of_pos (molChi_pos T h x)]
    unfold molChi
    exact Real.exp_le_exp.2 (by linarith [neg_abs_le (molH T h x), abs_molH_le T hB x])
  have hm : 1 ≤ max 1 (B * molKap * T) := le_max_left _ _
  refine ⟨contDiff_molChi T hh, cutN_nonneg B T, fun x => ?_, fun x j => ?_⟩
  · calc |molChi T h x| ≤ Real.exp B := hchi x
      _ = Real.exp B * 1 := (mul_one _).symm
      _ ≤ cutN B T := mul_le_mul_of_nonneg_left hm (Real.exp_pos B).le
  · have hd := abs_fderiv_molH_le T hh hB x (unitE j)
    rw [invEps_eq hT, W12RefOpBound3D.norm_unitE, mul_one] at hd
    show |fderiv ℝ (molChi T h) x (unitE j)| ≤ cutN B T
    rw [fderiv_molChi_apply T hh, abs_neg, abs_mul]
    calc |molChi T h x| * |fderiv ℝ (molH T h) x (unitE j)|
        ≤ Real.exp B * (B * molKap * T) :=
          mul_le_mul (hchi x) hd (abs_nonneg _) (Real.exp_pos B).le
      _ ≤ cutN B T := mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos B).le

/-! ## R2: ellipticity from the conductivity bounds -/

section Ellip

variable {γ : R3 → ℝ} {dγ : R3 → R3} {c C R : ℝ}

/-- `expW (habF γ) = γ` for a positive conductivity. -/
theorem expW_habF_eq (hγ : HabConductivityW12 γ dγ c C R) : expW (habF γ) = γ := by
  funext x
  have hx : 0 < γ x := lt_of_lt_of_le hγ.pos (hγ.lower x)
  simp only [expW, habF]
  rw [show 2 * (1 / 2 * Real.log (γ x)) = Real.log (γ x) by ring, Real.exp_log hx]

/-- **Box ellipticity** of `isoMat3 (expW (habF γ))` for every `[c_min, C_max] ⊇ [c, C]`. -/
theorem isMeasurableAnisoElliptic_habW12 (hγ : HabConductivityW12 γ dγ c C R) (L : ℝ)
    {c_min C_max : ℝ} (hc : c_min ≤ c) (hC : C ≤ C_max) :
    IsMeasurableAnisoElliptic L c_min C_max (isoMat3 (expW (habF γ))) := by
  rw [expW_habF_eq hγ]
  exact isMeasurableAnisoElliptic_isoMat3 hγ.meas.aestronglyMeasurable
    (Eventually.of_forall fun x => ⟨hc.trans (hγ.lower x), (hγ.upper x).trans hC⟩)

end Ellip

/-! ## The closed theorem with the explicit cut and ellipticity -/

section Closed

variable {γ₁ γ₂ : R3 → ℝ} {dγ₁ dγ₂ : R3 → R3} {c₁ C₁ c₂ C₂ R : ℝ} {ω₁ ω₂ : ℝ → ℝ}

set_option maxHeartbeats 1600000 in
-- instantiates `stability_w12_closed` at the explicit cuts and ellipticity
/-- **Rough `W^{1,2}` Calderón stability with explicit cuts.** As `stability_w12_closed`, with
`N_j = cutN K T` (`K = energyK`) and the box ellipticity proved from `c_j ≤ γ_j ≤ C_j`
(`c_min = min c₁ c₂`, `C_max = max C₁ C₂`). The only hypothesis on the data is
`HasWeakDtNDistLe … δ`; the rest are the a priori class (`HabConductivityW12`, moduli `ω_j` of
`a_j = ∇ log √γ_j`), the box `L ≥ 2(R+2)` and the free parameters. -/
theorem stability_w12_closed_explicit (hγ₁ : HabConductivityW12 γ₁ dγ₁ c₁ C₁ R)
    (hγ₂ : HabConductivityW12 γ₂ dγ₂ c₂ C₂ R)
    (hωm₁ : Monotone ω₁) (hω0₁ : ∀ t, 0 ≤ ω₁ t)
    (hω₁ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖habA γ₁ dγ₁ (x - z) - habA γ₁ dγ₁ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₁ ‖z‖ ^ 2))
    (hωm₂ : Monotone ω₂) (hω0₂ : ∀ t, 0 ≤ ω₂ t)
    (hω₂ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖habA γ₂ dγ₂ (x - z) - habA γ₂ dγ₂ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₂ ‖z‖ ^ 2))
    {L : ℝ} (hL : 0 < L) (hLR : 2 * (R + 2) ≤ L)
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : HasWeakDtNDistLe hL (lt_min hγ₁.pos hγ₂.pos)
      (isMeasurableAnisoElliptic_habW12 hγ₁ L (min_le_left c₁ c₂) (le_max_left C₁ C₂))
      (isMeasurableAnisoElliptic_habW12 hγ₂ L (min_le_right c₁ c₂) (le_max_right C₁ C₂)) δ)
    {T T₀ T' ρ₁ ρ₂ lamA ρ lam T₁ : ℝ} (hT : 1 ≤ T) (hT₀ : 1 ≤ T₀) (hT' : 1 ≤ T')
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hlamA : 0 < lamA) (hρ : 0 < ρ) (hρT : 2 * π * ρ ≤ T)
    (hlam : 0 < lam) :
    ENNReal.ofReal (Real.exp (-energyK c₁ C₁ c₂ C₂) * ∫ x, ‖dA γ₁ dγ₁ γ₂ dγ₂ x‖ ^ 2) ≤
      finalBound c₁ C₁ c₂ C₂ R (∫ y, ‖habA γ₁ dγ₁ y‖ ^ 2) (∫ y, ‖habA γ₂ dγ₂ y‖ ^ 2) ω₁ ω₂
        T T₀ T' ρ₁ ρ₂ lamA ρ lam T₁
        (ENNReal.ofReal (dataOmega (energyK c₁ C₁ c₂ C₂) (∫ y, ‖habA γ₁ dγ₁ y‖ ^ 2)
          (∫ y, ‖habA γ₂ dγ₂ y‖ ^ 2) ω₁ ω₂ T L δ (cutN (energyK c₁ C₁ c₂ C₂) T)
          (cutN (energyK c₁ C₁ c₂ C₂) T) (36 * π * L ^ 3) ρ₁ ρ₂)) :=
  stability_w12_closed (T₁ := T₁) hγ₁ hγ₂ hωm₁ hω0₁ hω₁ hωm₂ hω0₂ hω₂ hL hLR
    (lt_min hγ₁.pos hγ₂.pos) hδ0 hδ hT hT₀ hT'
    (isCut_molChi hT ((hγ₁.memLp_habF 2).locallyIntegrable (by norm_num))
      (abs_habF_le_left hγ₁ c₂ C₂))
    (isCut_molChi hT ((hγ₂.memLp_habF 2).locallyIntegrable (by norm_num))
      (abs_habF_le_right hγ₂ c₁ C₁))
    (cutN_nonneg _ _) (cutN_nonneg _ _) hρ₁ hρ₂ hlamA hρ hρT hlam

end Closed

/-! ## R5: the example with no data-error hypothesis -/

set_option maxHeartbeats 1600000 in
-- `stability_w12_closed_explicit` on `γ₁ = 1`, `γ₂ = β`
/-- **The example, closed.** For `γ₁ = 1` and the rough `γ₂ = β` (`∇β ~ ‖x‖^{-1/2}`, not
Lipschitz, `β ≠ 1` on a set of positive measure), whose weak Dirichlet-to-Neumann maps on the box
`L ≥ 6` are `δ`-close, the final bound holds with the constant moduli `ω_j ≡ 2 ‖a_j‖₂` and the
explicit cuts. No data-error hypothesis is left: `hδ` is the data. -/
theorem stability_w12_example_closed {L : ℝ} (hL : 0 < L) (hLR : 2 * (1 + 2) ≤ L)
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : HasWeakDtNDistLe hL (lt_min one_habConductivityW12.pos betaW_habConductivityW12.pos)
      (isMeasurableAnisoElliptic_habW12 one_habConductivityW12 L (min_le_left 1 1)
        (le_max_left 1 (5 / 4)))
      (isMeasurableAnisoElliptic_habW12 betaW_habConductivityW12 L (min_le_right 1 1)
        (le_max_right 1 (5 / 4))) δ)
    {T T₀ T' ρ₁ ρ₂ lamA ρ lam T₁ : ℝ} (hT : 1 ≤ T) (hT₀ : 1 ≤ T₀) (hT' : 1 ≤ T')
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hlamA : 0 < lamA) (hρ : 0 < ρ) (hρT : 2 * π * ρ ≤ T)
    (hlam : 0 < lam) :
    ENNReal.ofReal (Real.exp (-energyK 1 1 1 (5 / 4)) *
        ∫ x, ‖dA (fun _ => (1 : ℝ)) (fun _ => (0 : R3)) betaW dphiW x‖ ^ 2) ≤
      finalBound 1 1 1 (5 / 4) 1 (∫ y, ‖habA (fun _ => (1 : ℝ)) (fun _ => (0 : R3)) y‖ ^ 2)
        (∫ y, ‖habA betaW dphiW y‖ ^ 2)
        (fun _ => 2 * √(∫ y, ‖habA (fun _ => (1 : ℝ)) (fun _ => (0 : R3)) y‖ ^ 2))
        (fun _ => 2 * √(∫ y, ‖habA betaW dphiW y‖ ^ 2)) T T₀ T' ρ₁ ρ₂ lamA ρ lam T₁
        (ENNReal.ofReal (dataOmega (energyK 1 1 1 (5 / 4))
          (∫ y, ‖habA (fun _ => (1 : ℝ)) (fun _ => (0 : R3)) y‖ ^ 2)
          (∫ y, ‖habA betaW dphiW y‖ ^ 2)
          (fun _ => 2 * √(∫ y, ‖habA (fun _ => (1 : ℝ)) (fun _ => (0 : R3)) y‖ ^ 2))
          (fun _ => 2 * √(∫ y, ‖habA betaW dphiW y‖ ^ 2)) T L δ (cutN (energyK 1 1 1 (5 / 4)) T)
          (cutN (energyK 1 1 1 (5 / 4)) T) (36 * π * L ^ 3) ρ₁ ρ₂)) :=
  stability_w12_closed_explicit (T₁ := T₁) one_habConductivityW12 betaW_habConductivityW12
    monotone_const (fun _ => by positivity)
    (lintegral_translate_sub_le one_habConductivityW12.measurable_habA
      one_habConductivityW12.memLp_habA_two)
    monotone_const (fun _ => by positivity)
    (lintegral_translate_sub_le betaW_habConductivityW12.measurable_habA
      betaW_habConductivityW12.memLp_habA_two)
    hL hLR hδ0 hδ hT hT₀ hT' hρ₁ hρ₂ hlamA hρ hρT hlam

end MathlibExt.Analysis.Scattering.W12StabCutExplicit3D
