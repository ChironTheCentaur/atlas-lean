/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12StabCutExplicit3D
public import MathlibExt.Analysis.Scattering.W12StabEnergySmooth3D

/-!
# The final explicit stability theorem with the smooth energy step (SB5d re-thread)

CAL-STAB-ROUGH-W12-3D, SB5d. `stability_w12_smooth` is `W12StabFinal3D.stability_w12` with
`energy_bound` replaced by `W12StabEnergySmooth3D.energy_bound_smooth`. In `finalBoundSmooth`
the level-`λ` tail enters only as `e^K K (1 + ‖habKer‖₁) (epsU₁ + epsU₂)`: the factor
`|B_ρ|^{1/2}` of `finalBound` is gone, so the bound no longer has a floor in `ρ`. The data
ball has radius `2ρ` (the cut `ψ_ρ` lives on `|ξ| ≤ 2ρ`), hence `2π(2ρ) ≤ T`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12StabFinalSmooth3D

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
open MathlibExt.Analysis.Scattering.W12StabFinal3D
open MathlibExt.Analysis.Scattering.W12StabEnergySmooth3D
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
open MathlibExt.Analysis.Scattering.W12StabFrameAvg3D
open MathlibExt.Analysis.Scattering.HabermanBrownProduct3D
open MathlibExt.Analysis.Scattering.RoughJumpWitness3D
open MathlibExt.Analysis.Scattering.W12StabClosed3D
open MathlibExt.Analysis.Scattering.W12StabExample3D
open MathlibExt.Analysis.Scattering.W12StabCutExplicit3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- **The explicit right-hand side with the smooth energy step.** As `finalBound`, with the
ball radius `2ρ` and the tail term `e^K K ‖habKer‖₁ (epsU₁ + epsU₂)` in place of
`‖g‖₂ ((epsU₁ + epsU₂)² |B_ρ|)^{1/2}`. -/
def finalBoundSmooth (c₁ C₁ c₂ C₂ R A₁ A₂ : ℝ) (ω₁ ω₂ : ℝ → ℝ)
    (T T₀ T' ρ₁ ρ₂ lamA ρ lam T₁ : ℝ) (Dav : ℝ≥0∞) : ℝ≥0∞ :=
  (ENNReal.ofReal ((Real.exp (energyK c₁ C₁ c₂ C₂) * energyK c₁ C₁ c₂ C₂) ^ 2) *
      volume (closedBall (0 : R3) R)) ^ (1 / 2 : ℝ) *
      (ballHab (energyK c₁ C₁ c₂ C₂) R A₁ A₂ ω₁ ω₂ T T₀ T' ρ₁ ρ₂ lamA (2 * ρ) Dav) ^ (1 / 2 : ℝ) +
    ENNReal.ofReal (Real.exp (energyK c₁ C₁ c₂ C₂) * energyK c₁ C₁ c₂ C₂ * kerL1 *
      (epsU A₁ ω₁ lam T₁ + epsU A₂ ω₂ lam T₁)) +
    3 * ((ENNReal.ofReal (2 * (Real.exp (energyK c₁ C₁ c₂ C₂) *
          (energyK c₁ C₁ c₂ C₂ + 1)) ^ 2) * (ENNReal.ofReal A₁ + ENNReal.ofReal A₂)) ^ (1 / 2 : ℝ) *
      ENNReal.ofReal (3 * (2 * (ω₁ (4 / (2 * π * ρ)) ^ 2 + ω₂ (4 / (2 * π * ρ)) ^ 2))) ^
        (1 / 2 : ℝ)) +
    ((ENNReal.ofReal ((2 * π * ρ) ^ 2))⁻¹ *
        (ENNReal.ofReal (2 * (Real.exp (energyK c₁ C₁ c₂ C₂) * (energyK c₁ C₁ c₂ C₂ + 1)) ^ 2) *
          (ENNReal.ofReal A₁ + ENNReal.ofReal A₂))) ^ (1 / 2 : ℝ) *
      ENNReal.ofReal (lam * (A₁ + A₂)) ^ (1 / 2 : ℝ) +
    ENNReal.ofReal (Real.exp (energyK c₁ C₁ c₂ C₂) * energyK c₁ C₁ c₂ C₂ *
      (epsU A₁ ω₁ lam T₁ + epsU A₂ ω₂ lam T₁))

section Final

variable {γ₁ γ₂ : R3 → ℝ} {dγ₁ dγ₂ : R3 → R3} {c₁ C₁ c₂ C₂ R : ℝ} {ω₁ ω₂ : ℝ → ℝ}

set_option maxHeartbeats 1600000 in
-- the final assembly
/-- **SB5d headline: explicit stability with the smooth energy step, any two media.** Same
hypotheses as `stability_w12`, except `2π(2ρ) ≤ T`. -/
theorem stability_w12_smooth (hγ₁ : HabConductivityW12 γ₁ dγ₁ c₁ C₁ R)
    (hγ₂ : HabConductivityW12 γ₂ dγ₂ c₂ C₂ R)
    (hωm₁ : Monotone ω₁) (hω0₁ : ∀ t, 0 ≤ ω₁ t)
    (hω₁ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖habA γ₁ dγ₁ (x - z) - habA γ₁ dγ₁ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₁ ‖z‖ ^ 2))
    (hωm₂ : Monotone ω₂) (hω0₂ : ∀ t, 0 ≤ ω₂ t)
    (hω₂ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖habA γ₂ dγ₂ (x - z) - habA γ₂ dγ₂ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₂ ‖z‖ ^ 2))
    {T T₀ T' ρ₁ ρ₂ lamA ρ lam T₁ : ℝ} (hT : 1 ≤ T) (hT₀ : 1 ≤ T₀) (hT' : 1 ≤ T')
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hlamA : 0 < lamA) (hρ : 0 < ρ) (hρT : 2 * π * (2 * ρ) ≤ T)
    (hlam : 0 < lam)
    (Dd : ℝ → Rot → ℝ≥0∞) (hDm : Measurable (Function.uncurry Dd))
    (hD : ∀ (τ : ℝ) (hτ : τ ∈ Icc T (2 * T)) (U : Rot)
      (P : PieceData τ (stdFrame3.map (rotU U).symm)), P.η = (fun x => cutBump R x) →
        HabRealise6 τ (stdFrame3.map (rotU U).symm) P.Φ P.DΦ → Dd τ U ≠ ⊤ →
        FrameDataBound (hγ₁.memLp_habF 2) (abs_habF_le_left hγ₁ c₂ C₂)
          (hγ₂.memLp_habF 2) (abs_habF_le_right hγ₂ c₁ C₁) hT hτ P (norm_rot_e3 norm_single_two U)
          (Dd τ U).toReal) :
    ENNReal.ofReal (Real.exp (-energyK c₁ C₁ c₂ C₂) * ∫ x, ‖dA γ₁ dγ₁ γ₂ dγ₂ x‖ ^ 2) ≤
      finalBoundSmooth c₁ C₁ c₂ C₂ R (∫ y, ‖habA γ₁ dγ₁ y‖ ^ 2) (∫ y, ‖habA γ₂ dγ₂ y‖ ^ 2) ω₁ ω₂
        T T₀ T' ρ₁ ρ₂ lamA ρ lam T₁ (avgT T (fun τ => ∫⁻ U, Dd τ U ∂rotRho)) := by
  set K := energyK c₁ C₁ c₂ C₂ with hK
  set A₁ := ∫ y, ‖habA γ₁ dγ₁ y‖ ^ 2 with hA₁def
  set A₂ := ∫ y, ‖habA γ₂ dγ₂ y‖ ^ 2 with hA₂def
  set s := 4 / (2 * π * ρ) with hs
  -- the cut-off and the frame of `calderon_w12`
  set η₀ : R3 → ℝ := fun x => cutBump R x
  have hη0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η₀ := (cutBump R).contDiff
  have hη0c : HasCompactSupport η₀ := (cutBump R).hasCompactSupport
  have h01 : ∀ x, |η₀ x| ≤ 1 := fun x => by
    rw [abs_of_nonneg ((cutBump R).nonneg)]; exact (cutBump R).le_one
  have hone : ∀ x, ‖x‖ ≤ R + 1 → η₀ x = 1 := fun x hx =>
    (cutBump R).one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff]; exact hx.trans (by simp [cutBump]))
  have hη : Continuous (fun x => (η₀ x : ℂ)) :=
    Complex.continuous_ofReal.comp (cutBump R).continuous
  have hηc : HasCompactSupport (fun x => (η₀ x : ℂ)) :=
    hη0c.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  -- the energy step
  have hE := energy_bound_smooth hγ₁ hγ₂ hρ hlam.le (δ := 2 * (ω₁ s ^ 2 + ω₂ s ^ 2)) (by positivity)
    (fun k t ht => lintegral_dA_translate_le hγ₁ hγ₂ hωm₁ hω0₁ hω₁ hωm₂ hω0₂ hω₂ k t ht)
  refine hE.trans ?_
  -- the pieces
  have hg := lintegral_testG_sq_le hγ₁ hγ₂
  have hdg := lintegral_testDG_sq_le hγ₁ hγ₂
  rw [lintegral_enorm_sq_eq_vec hγ₁.memLp_habA_two,
    lintegral_enorm_sq_eq_vec hγ₂.memLp_habA_two] at hdg
  have hball : ∫⁻ k in closedBall (0 : R3) (2 * ρ),
      ‖habPotHat (habA γ₁ dγ₁) k - habPotHat (habA γ₂ dγ₂) k‖ₑ ^ 2 ≤
      ballHab K R A₁ A₂ ω₁ ω₂ T T₀ T' ρ₁ ρ₂ lamA (2 * ρ) (avgT T (fun τ => ∫⁻ U, Dd τ U ∂rotRho)) := by
    rw [lintegral_ball_habPotHat_eq (hγ₁.memLp_habF 2) hγ₁.habF_out hγ₁.hasWeakGrad_habF
      hγ₁.memLp_habA_two (hγ₂.memLp_habF 2) hγ₂.habF_out hγ₂.hasWeakGrad_habF
      hγ₂.memLp_habA_two (2 * ρ)]
    unfold ballHab
    gcongr
    exact lintegral_ball_limSym_le (hγ₁.memLp_habF 2) (abs_habF_le_left hγ₁ c₂ C₂) hγ₁.habF_out
      hγ₁.hasWeakGrad_habF hγ₁.memLp_habA_two hωm₁ hω0₁ hω₁
      (hγ₂.memLp_habF 2) (abs_habF_le_right hγ₂ c₁ C₁) hγ₂.habF_out
      hγ₂.hasWeakGrad_habF hγ₂.memLp_habA_two hωm₂ hω0₂ hω₂
      stdFrame3 norm_single_two inner_std_e1 inner_std_e2 hη0 hη0c h01 hone hη hηc
      hT hT₀ hT' hρ₁ hρ₂ hlamA (by positivity) hρT Dd hDm hD
  have heps := epsLam_le hγ₁ hγ₂ hωm₁ hω0₁ hω₁ hωm₂ hω0₂ hω₂ T₁ hlam
  have heps0 : 0 ≤ epsLam lam (wSq γ₁ dγ₁ γ₂ dγ₂) := integral_nonneg fun _ => abs_nonneg _
  have hw1 := integral_abs_wSq_le hγ₁ hγ₂
  have hK0 : 0 ≤ K := energyK_nonneg _ _ _ _
  have hk0 := kerL1_nonneg
  unfold finalBoundSmooth
  gcongr

end Final

theorem finalBoundSmooth_mono (c₁ C₁ c₂ C₂ R A₁ A₂ : ℝ) (ω₁ ω₂ : ℝ → ℝ)
    (T T₀ T' ρ₁ ρ₂ lamA ρ lam T₁ : ℝ) {D D' : ℝ≥0∞} (h : D ≤ D') :
    finalBoundSmooth c₁ C₁ c₂ C₂ R A₁ A₂ ω₁ ω₂ T T₀ T' ρ₁ ρ₂ lamA ρ lam T₁ D ≤
      finalBoundSmooth c₁ C₁ c₂ C₂ R A₁ A₂ ω₁ ω₂ T T₀ T' ρ₁ ρ₂ lamA ρ lam T₁ D' := by
  unfold finalBoundSmooth ballHab
  gcongr

section Closed2

variable {γ₁ γ₂ : R3 → ℝ} {dγ₁ dγ₂ : R3 → R3} {c₁ C₁ c₂ C₂ R : ℝ} {ω₁ ω₂ : ℝ → ℝ}

set_option maxHeartbeats 1600000 in
-- joins SB6c's final theorem with SB4c's averaged data error
/-- **Rough `W^{1,2}` Calderón stability, data error discharged, smooth energy step.** For `γ₁, γ₂ ∈ W^{1,2}` in
Haberman's setting (`c_j ≤ γ_j ≤ C_j`, `γ_j = 1` off `B_R`) with `L²` translation moduli `ω_j` of
`a_j = ∇ log √γ_j`, whose weak Dirichlet-to-Neumann maps on the box of side `L ≥ 2(R+2)` are
`δ`-close (`HasWeakDtNDistLe`), with cuts `N_j ≥ 0` of the mollified media, and free parameters
`T, T₀, T' ≥ 1`, `ρ₁, ρ₂, λ_A, ρ, λ > 0` (`2π(2ρ) ≤ T`), `T₁`:
`e^{-K} ‖a₁ − a₂‖₂² ≤ finalBoundSmooth(…; ofReal (dataOmega(K, ‖a_j‖₂², ω_j; T, L, δ, N_j, 36πL³; ρ_j)))`.
No named input is left. -/
theorem stability_w12_smooth_closed (hγ₁ : HabConductivityW12 γ₁ dγ₁ c₁ C₁ R)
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
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hlamA : 0 < lamA) (hρ : 0 < ρ) (hρT : 2 * π * (2 * ρ) ≤ T)
    (hlam : 0 < lam) :
    ENNReal.ofReal (Real.exp (-energyK c₁ C₁ c₂ C₂) * ∫ x, ‖dA γ₁ dγ₁ γ₂ dγ₂ x‖ ^ 2) ≤
      finalBoundSmooth c₁ C₁ c₂ C₂ R (∫ y, ‖habA γ₁ dγ₁ y‖ ^ 2) (∫ y, ‖habA γ₂ dγ₂ y‖ ^ 2) ω₁ ω₂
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
  refine (stability_w12_smooth (T₁ := T₁) hγ₁ hγ₂ hωm₁ hω0₁ hω₁ hωm₂ hω0₂ hω₂ hT hT₀ hT' hρ₁ hρ₂ hlamA hρ hρT hlam
    Dd (measurable_dataErrDd h0 h0c _ _ _ _ _ _ _ _ _ _ _)
    (fun τ hτ U P hPη hR6 hfin => frameDataBound_dataErrDd (hγ₁.memLp_habF 2)
      (abs_habF_le_left hγ₁ c₂ C₂) hγ₁.habF_out (hγ₂.memLp_habF 2) (abs_habF_le_right hγ₂ c₁ C₁)
      hγ₂.habF_out hT stdFrame3 norm_single_two inner_std_e1 inner_std_e2 hone hL hLR hc_min hδ0 hδ
      hN₁ hN₂ τ hτ U P hPη hR6 hfin)).trans ?_
  exact finalBoundSmooth_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ <|
    avg_dataErrDd_le_box (hγ₁.memLp_habF 2) (abs_habF_le_left hγ₁ c₂ C₂) hγ₁.habF_out
      hγ₁.hasWeakGrad_habF hγ₁.memLp_habA_two hωm₁ hω0₁ hω₁
      (hγ₂.memLp_habF 2) (abs_habF_le_right hγ₂ c₁ C₁) hγ₂.habF_out
      hγ₂.hasWeakGrad_habF hγ₂.memLp_habA_two hωm₂ hω0₂ hω₂
      stdFrame3 norm_single_two inner_std_e1 inner_std_e2 h0 h0c h01 hone hT hL hδ0 hN₁0 hN₂0 hρ₁ hρ₂


set_option maxHeartbeats 1600000 in
-- the explicit cuts
/-- `stability_w12_smooth_closed` with the explicit cuts `cutN` and the ellipticity of the media. -/
theorem stability_w12_smooth_closed_explicit (hγ₁ : HabConductivityW12 γ₁ dγ₁ c₁ C₁ R)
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
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hlamA : 0 < lamA) (hρ : 0 < ρ) (hρT : 2 * π * (2 * ρ) ≤ T)
    (hlam : 0 < lam) :
    ENNReal.ofReal (Real.exp (-energyK c₁ C₁ c₂ C₂) * ∫ x, ‖dA γ₁ dγ₁ γ₂ dγ₂ x‖ ^ 2) ≤
      finalBoundSmooth c₁ C₁ c₂ C₂ R (∫ y, ‖habA γ₁ dγ₁ y‖ ^ 2) (∫ y, ‖habA γ₂ dγ₂ y‖ ^ 2) ω₁ ω₂
        T T₀ T' ρ₁ ρ₂ lamA ρ lam T₁
        (ENNReal.ofReal (dataOmega (energyK c₁ C₁ c₂ C₂) (∫ y, ‖habA γ₁ dγ₁ y‖ ^ 2)
          (∫ y, ‖habA γ₂ dγ₂ y‖ ^ 2) ω₁ ω₂ T L δ (cutN (energyK c₁ C₁ c₂ C₂) T)
          (cutN (energyK c₁ C₁ c₂ C₂) T) (36 * π * L ^ 3) ρ₁ ρ₂)) :=
  stability_w12_smooth_closed (T₁ := T₁) hγ₁ hγ₂ hωm₁ hω0₁ hω₁ hωm₂ hω0₂ hω₂ hL hLR
    (lt_min hγ₁.pos hγ₂.pos) hδ0 hδ hT hT₀ hT'
    (isCut_molChi hT ((hγ₁.memLp_habF 2).locallyIntegrable (by norm_num))
      (abs_habF_le_left hγ₁ c₂ C₂))
    (isCut_molChi hT ((hγ₂.memLp_habF 2).locallyIntegrable (by norm_num))
      (abs_habF_le_right hγ₂ c₁ C₁))
    (cutN_nonneg _ _) (cutN_nonneg _ _) hρ₁ hρ₂ hlamA hρ hρT hlam

end Closed2

/-! ## R5: the example with no data-error hypothesis -/

set_option maxHeartbeats 1600000 in
-- `stability_w12_closed_explicit` on `γ₁ = 1`, `γ₂ = β`
/-- **The example, closed.** For `γ₁ = 1` and the rough `γ₂ = β` (`∇β ~ ‖x‖^{-1/2}`, not
Lipschitz, `β ≠ 1` on a set of positive measure), whose weak Dirichlet-to-Neumann maps on the box
`L ≥ 6` are `δ`-close, the final bound holds with the constant moduli `ω_j ≡ 2 ‖a_j‖₂` and the
explicit cuts. No data-error hypothesis is left: `hδ` is the data. -/
theorem stability_w12_smooth_example_closed {L : ℝ} (hL : 0 < L) (hLR : 2 * (1 + 2) ≤ L)
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : HasWeakDtNDistLe hL (lt_min one_habConductivityW12.pos betaW_habConductivityW12.pos)
      (isMeasurableAnisoElliptic_habW12 one_habConductivityW12 L (min_le_left 1 1)
        (le_max_left 1 (5 / 4)))
      (isMeasurableAnisoElliptic_habW12 betaW_habConductivityW12 L (min_le_right 1 1)
        (le_max_right 1 (5 / 4))) δ)
    {T T₀ T' ρ₁ ρ₂ lamA ρ lam T₁ : ℝ} (hT : 1 ≤ T) (hT₀ : 1 ≤ T₀) (hT' : 1 ≤ T')
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hlamA : 0 < lamA) (hρ : 0 < ρ) (hρT : 2 * π * (2 * ρ) ≤ T)
    (hlam : 0 < lam) :
    ENNReal.ofReal (Real.exp (-energyK 1 1 1 (5 / 4)) *
        ∫ x, ‖dA (fun _ => (1 : ℝ)) (fun _ => (0 : R3)) betaW dphiW x‖ ^ 2) ≤
      finalBoundSmooth 1 1 1 (5 / 4) 1 (∫ y, ‖habA (fun _ => (1 : ℝ)) (fun _ => (0 : R3)) y‖ ^ 2)
        (∫ y, ‖habA betaW dphiW y‖ ^ 2)
        (fun _ => 2 * √(∫ y, ‖habA (fun _ => (1 : ℝ)) (fun _ => (0 : R3)) y‖ ^ 2))
        (fun _ => 2 * √(∫ y, ‖habA betaW dphiW y‖ ^ 2)) T T₀ T' ρ₁ ρ₂ lamA ρ lam T₁
        (ENNReal.ofReal (dataOmega (energyK 1 1 1 (5 / 4))
          (∫ y, ‖habA (fun _ => (1 : ℝ)) (fun _ => (0 : R3)) y‖ ^ 2)
          (∫ y, ‖habA betaW dphiW y‖ ^ 2)
          (fun _ => 2 * √(∫ y, ‖habA (fun _ => (1 : ℝ)) (fun _ => (0 : R3)) y‖ ^ 2))
          (fun _ => 2 * √(∫ y, ‖habA betaW dphiW y‖ ^ 2)) T L δ (cutN (energyK 1 1 1 (5 / 4)) T)
          (cutN (energyK 1 1 1 (5 / 4)) T) (36 * π * L ^ 3) ρ₁ ρ₂)) :=
  stability_w12_smooth_closed_explicit (T₁ := T₁) one_habConductivityW12 betaW_habConductivityW12
    monotone_const (fun _ => by positivity)
    (lintegral_translate_sub_le one_habConductivityW12.measurable_habA
      one_habConductivityW12.memLp_habA_two)
    monotone_const (fun _ => by positivity)
    (lintegral_translate_sub_le betaW_habConductivityW12.measurable_habA
      betaW_habConductivityW12.memLp_habA_two)
    hL hLR hδ0 hδ hT hT₀ hT' hρ₁ hρ₂ hlamA hρ hρT hlam


end MathlibExt.Analysis.Scattering.W12StabFinalSmooth3D
