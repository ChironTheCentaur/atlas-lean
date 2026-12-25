/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12StabFinal3D
public import MathlibExt.Analysis.Scattering.W12StabFrameAvg3D

/-!
# Rough `W^{1,2}` Calderón stability with the data error discharged (CAL-STAB-ROUGH-W12, SB6c)

`W12StabFinal3D.stability_w12` takes the data error as its only named input `FrameDataBound`.
`W12StabFrameAvg3D` (SB4c) proves it for `Dd = dataErrDd …` and bounds its average by
`dataOmega`. Here the two are joined:

* `finalBound_mono`: `finalBound` is monotone in the averaged data error;
* `stability_w12_closed`: `e^{-K} ‖a₁ − a₂‖₂² ≤ finalBound(…; ofReal dataOmega(…))` for any two
  `W^{1,2}` media whose Dirichlet-to-Neumann data are `δ`-close on the box (`HasWeakDtNDistLe`),
  with only the box, ellipticity, cut and modulus hypotheses left.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12StabClosed3D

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

local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem finalBound_mono (c₁ C₁ c₂ C₂ R A₁ A₂ : ℝ) (ω₁ ω₂ : ℝ → ℝ)
    (T T₀ T' ρ₁ ρ₂ lamA ρ lam T₁ : ℝ) {D D' : ℝ≥0∞} (h : D ≤ D') :
    finalBound c₁ C₁ c₂ C₂ R A₁ A₂ ω₁ ω₂ T T₀ T' ρ₁ ρ₂ lamA ρ lam T₁ D ≤
      finalBound c₁ C₁ c₂ C₂ R A₁ A₂ ω₁ ω₂ T T₀ T' ρ₁ ρ₂ lamA ρ lam T₁ D' := by
  unfold finalBound ballHab
  gcongr

section Closed

variable {γ₁ γ₂ : R3 → ℝ} {dγ₁ dγ₂ : R3 → R3} {c₁ C₁ c₂ C₂ R : ℝ} {ω₁ ω₂ : ℝ → ℝ}

set_option maxHeartbeats 1600000 in
-- joins SB6c's final theorem with SB4c's averaged data error
/-- **Rough `W^{1,2}` Calderón stability, data error discharged.** For `γ₁, γ₂ ∈ W^{1,2}` in
Haberman's setting (`c_j ≤ γ_j ≤ C_j`, `γ_j = 1` off `B_R`) with `L²` translation moduli `ω_j` of
`a_j = ∇ log √γ_j`, whose weak Dirichlet-to-Neumann maps on the box of side `L ≥ 2(R+2)` are
`δ`-close (`HasWeakDtNDistLe`), with cuts `N_j ≥ 0` of the mollified media, and free parameters
`T, T₀, T' ≥ 1`, `ρ₁, ρ₂, λ_A, ρ, λ > 0` (`2πρ ≤ T`), `T₁`:
`e^{-K} ‖a₁ − a₂‖₂² ≤ finalBound(…; ofReal (dataOmega(K, ‖a_j‖₂², ω_j; T, L, δ, N_j, 36πL³; ρ_j)))`.
No named input is left. -/
theorem stability_w12_closed (hγ₁ : HabConductivityW12 γ₁ dγ₁ c₁ C₁ R)
    (hγ₂ : HabConductivityW12 γ₂ dγ₂ c₂ C₂ R)
    (hωm₁ : Monotone ω₁) (hω0₁ : ∀ t, 0 ≤ ω₁ t)
    (hω₁ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖habA γ₁ dγ₁ (x - z) - habA γ₁ dγ₁ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₁ ‖z‖ ^ 2))
    (hωm₂ : Monotone ω₂) (hω0₂ : ∀ t, 0 ≤ ω₂ t)
    (hω₂ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖habA γ₂ dγ₂ (x - z) - habA γ₂ dγ₂ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₂ ‖z‖ ^ 2))
    {L c_min C_max : ℝ} (hL : 0 < L) (hLR : 2 * (R + 2) ≤ L) (hc_min : 0 < c_min)
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 (expW (habF γ₁)))}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 (expW (habF γ₂)))}
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : HasWeakDtNDistLe hL hc_min hE₁ hE₂ δ)
    {T T₀ T' ρ₁ ρ₂ lamA ρ lam T₁ N₁ N₂ : ℝ} (hT : 1 ≤ T) (hT₀ : 1 ≤ T₀) (hT' : 1 ≤ T')
    (hN₁ : IsCut (molChi T (habF γ₁)) N₁) (hN₂ : IsCut (molChi T (habF γ₂)) N₂)
    (hN₁0 : 0 ≤ N₁) (hN₂0 : 0 ≤ N₂)
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hlamA : 0 < lamA) (hρ : 0 < ρ) (hρT : 2 * π * ρ ≤ T)
    (hlam : 0 < lam) :
    ENNReal.ofReal (Real.exp (-energyK c₁ C₁ c₂ C₂) * ∫ x, ‖dA γ₁ dγ₁ γ₂ dγ₂ x‖ ^ 2) ≤
      finalBound c₁ C₁ c₂ C₂ R (∫ y, ‖habA γ₁ dγ₁ y‖ ^ 2) (∫ y, ‖habA γ₂ dγ₂ y‖ ^ 2) ω₁ ω₂
        T T₀ T' ρ₁ ρ₂ lamA ρ lam T₁
        (ENNReal.ofReal (dataOmega (energyK c₁ C₁ c₂ C₂) (∫ y, ‖habA γ₁ dγ₁ y‖ ^ 2)
          (∫ y, ‖habA γ₂ dγ₂ y‖ ^ 2) ω₁ ω₂ T L δ N₁ N₂ (36 * π * L ^ 3) ρ₁ ρ₂)) := by
  set η₀ : R3 → ℝ := fun x => cutBump R x
  have h0 : Continuous η₀ := (cutBump R).continuous
  have h0c : HasCompactSupport η₀ := (cutBump R).hasCompactSupport
  have h01 : ∀ x, |η₀ x| ≤ 1 := fun x => by
    rw [abs_of_nonneg ((cutBump R).nonneg)]; exact (cutBump R).le_one
  have hone : ∀ x, ‖x‖ ≤ R + 1 → η₀ x = 1 := fun x hx =>
    (cutBump R).one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff]; exact hx.trans (by simp [cutBump]))
  set Dd := dataErrDd η₀ (energyK c₁ C₁ c₂ C₂) T L δ N₁ N₂ (∫ x, (boxBump hL x) ^ 2)
    (habF γ₁) (habF γ₂) stdFrame3 (EuclideanSpace.single 2 1) with hDd
  refine (stability_w12 (T₁ := T₁) hγ₁ hγ₂ hωm₁ hω0₁ hω₁ hωm₂ hω0₂ hω₂ hT hT₀ hT' hρ₁ hρ₂ hlamA hρ hρT hlam
    Dd (measurable_dataErrDd h0 h0c _ _ _ _ _ _ _ _ _ _ _)
    (fun τ hτ U P hPη hR6 hfin => frameDataBound_dataErrDd (hγ₁.memLp_habF 2)
      (abs_habF_le_left hγ₁ c₂ C₂) hγ₁.habF_out (hγ₂.memLp_habF 2) (abs_habF_le_right hγ₂ c₁ C₁)
      hγ₂.habF_out hT stdFrame3 norm_single_two inner_std_e1 inner_std_e2 hone hL hLR hc_min hδ0 hδ
      hN₁ hN₂ τ hτ U P hPη hR6 hfin)).trans ?_
  exact finalBound_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ <|
    avg_dataErrDd_le_box (hγ₁.memLp_habF 2) (abs_habF_le_left hγ₁ c₂ C₂) hγ₁.habF_out
      hγ₁.hasWeakGrad_habF hγ₁.memLp_habA_two hωm₁ hω0₁ hω₁
      (hγ₂.memLp_habF 2) (abs_habF_le_right hγ₂ c₁ C₁) hγ₂.habF_out
      hγ₂.hasWeakGrad_habF hγ₂.memLp_habA_two hωm₂ hω0₂ hω₂
      stdFrame3 norm_single_two inner_std_e1 inner_std_e2 h0 h0c h01 hone hT hL hδ0 hN₁0 hN₂0 hρ₁ hρ₂

end Closed

end MathlibExt.Analysis.Scattering.W12StabClosed3D
