/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12StabFrameData3D
public import MathlibExt.Analysis.Scattering.W12StabRate3D

/-!
# The data error averaged over frames (CAL-STAB-ROUGH-W12, SB4 slice 3c, R6)

`W12StabFrameData3D.frameDataBound_of_dataErr` bounds the data error of ONE frame by
`dataErrD … M₁ M₂ …`, `M₁`, `M₂` the Hilbert–Schmidt sizes of the two sources at the full potential
`molV`. Those sizes are the frame-dependent `srcHS` integrals, finite only on average. Here:

* `gammaW_qSrc_le_split_of`: Haberman's `Γ` split for any integrable potential `V`;
* `gammaW_qSrc_molV_le`: `Γ_T(q_T) ≤ gamOmegaV` for the FULL potential `molV`;
* `srcBndV`, `avg_srcHS_le_srcBndV`, `srcBndV_le`: the averaged source bound at `molV`;
* `dataErrDd`: the data-error constant as a function of `(τ, U)`, `⊤` where a source size is;
* `measurable_dataErrDd`, `frameDataBound_dataErrDd` (the `hD` of SB6c, for every rotated
  frame and every piece data with `P.η = η₀`), `avg_dataErrDd_le` (`≤ ofReal dataOmega`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12StabFrameAvg3D

open MeasureTheory Real FourierTransform ContinuousLinearMap RCLike SchwartzMap LineDeriv
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate SchwartzMap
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
open MathlibExt.Analysis.Scattering.W12StabRank3D
open MathlibExt.Analysis.Scattering.W12StabKernel3D
open MathlibExt.Analysis.Scattering.W12RotationLimit3D
open MathlibExt.Analysis.Scattering.W12RotationTest3D
open MathlibExt.Analysis.Scattering.W12StabKernelRate3D
open MathlibExt.Analysis.Scattering.W12MollifiedRates3D
open Filter Set
open MathlibExt.Analysis.Scattering.W12TraceDecayRates3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D
open MathlibExt.Analysis.Scattering.W12CalderonCapstone3D
open MathlibExt.Analysis.Scattering.W12FTKernel3D
open MathlibExt.Analysis.Scattering.W12FTWindow3D
open MathlibExt.Analysis.Scattering.W12FreeKernelSymbol3D
open MathlibExt.Analysis.Scattering.W12LogRatioTest3D
open MathlibExt.Analysis.Scattering.W12MollifiedRate3D
open MathlibExt.Analysis.Scattering.W12PointMassTrace3D
open MathlibExt.Analysis.Scattering.W12SourceTailSplit3D
open MathlibExt.Analysis.Scattering.W12TraceAverage3D
open MathlibExt.Analysis.Scattering.W12TraceDecayAssembly3D
open MathlibExt.Analysis.Scattering.W12WindowLemma3D
open MathlibExt.Analysis.Scattering.W12WindowMajorant3D
open MeasureTheory Filter
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal _root_.InnerProductSpace
open MathlibExt.Analysis.Scattering.W12StabGamma3D
open MathlibExt.Analysis.Scattering.W12StabFrameErr3D
open scoped NNReal
open MathlibExt.Analysis.Scattering.W12StabTraceErr3D
open MathlibExt.Analysis.Scattering.W12StabJetBessel3D
open MathlibExt.Analysis.Scattering.W12StabJetMul3D
open MathlibExt.Analysis.Scattering.W12StabBoxRealise3D
open MathlibExt.Analysis.Scattering.W12StabPairingErr3D
open MathlibExt.Analysis.Scattering.W12StabDataError3D
open MathlibExt.Analysis.Scattering.W12StabSizes3D
open MathlibExt.Analysis.Scattering.W12StabRate3D
open MathlibExt.Analysis.Scattering.W12StabFrameData3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)
local notation "L2" => Lp ℂ 2 (volume : Measure R3)

/-! ## Section 1: the `Γ` split for a general potential -/

section Split

variable {h : R3 → ℝ} {a : R3 → R3} {B R : ℝ} {ω : ℝ → ℝ}

/-- **The split** `Γ_T(q) ≤ 2 X + 12 ∑ₘ (Dₘ + Cₘ)` for `q = V + div G_T`, any integrable `V`
(the proof of `gammaW_qSrc_le_split`, which takes `V = V_g`). -/
theorem gammaW_qSrc_le_split_of (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume)
    {T : ℝ} (hT : 0 < T) (V : Lp ℂ ∞ (volume : Measure R3)) (hV : Integrable (V : R3 → ℂ)) :
    gammaW T (qSrc V (molG T (expW h) h)) ≤
      2 * (∫⁻ η, wG T η * ‖𝓕 (V : R3 → ℂ) ((2 * π)⁻¹ • η)‖ₑ ^ 2) +
        12 * ∑ m, ((∫⁻ η, ‖𝓕 (fun x => (molG T (expW h) h m : R3 → ℂ) x - aC a m x)
          ((2 * π)⁻¹ • η)‖ₑ ^ 2) +
          ∫⁻ η, wG T η * ENNReal.ofReal (‖η‖ ^ 2) * ‖𝓕 (aC a m) ((2 * π)⁻¹ • η)‖ₑ ^ 2) := by
  set r : ℝ := (2 * π)⁻¹
  set X : R3 → ℝ≥0∞ := fun η => wG T η * ‖𝓕 (V : R3 → ℂ) (r • η)‖ₑ ^ 2
  set D : Fin 3 → R3 → ℝ≥0∞ := fun m η =>
    ‖𝓕 (fun x => (molG T (expW h) h m : R3 → ℂ) x - aC a m x) (r • η)‖ₑ ^ 2
  set C : Fin 3 → R3 → ℝ≥0∞ := fun m η =>
    wG T η * ENNReal.ofReal (‖η‖ ^ 2) * ‖𝓕 (aC a m) (r • η)‖ₑ ^ 2
  have hXm : Measurable X := (measurable_wG T).mul
    (((continuous_fourier_of_integrable hV).comp
      (continuous_const_smul r)).measurable.eNorm.pow_const 2)
  have hDm : ∀ m, Measurable (D m) := fun m =>
    ((continuous_fourier_of_integrable ((integrable_molG T hh hB hR m).sub
      (integrable_aC hh hR hw ha m))).comp (continuous_const_smul r)).measurable.eNorm.pow_const 2
  have hCm : ∀ m, Measurable (C m) := fun m => ((measurable_wG T).mul
    (ENNReal.measurable_ofReal.comp (by fun_prop))).mul
    (((continuous_fourier_of_integrable (integrable_aC hh hR hw ha m)).comp
      (continuous_const_smul r)).measurable.eNorm.pow_const 2)
  have pt : ∀ η, wG T η * qSrc V (molG T (expW h) h) η ≤
      2 * X η + 12 * ∑ m, (D m η + C m η) := by
    intro η
    set b : Fin 3 → ℂ := fun m => 𝓕 (molG T (expW h) h m : R3 → ℂ) (r • η)
    have hq : qSrc V (molG T (expW h) h) η ≤
        2 * ‖𝓕 (V : R3 → ℂ) (r • η)‖ₑ ^ 2 +
          2 * (3 * ENNReal.ofReal (‖η‖ ^ 2) * ∑ m, ‖b m‖ₑ ^ 2) :=
      (W12LowPiecesHS3D.enorm_add_sq_le _ _).trans (add_le_add le_rfl (mul_le_mul' le_rfl
        (enorm_div_part_le η b)))
    have hb : ∀ m, ‖b m‖ₑ ^ 2 ≤ 2 * D m η + 2 * ‖𝓕 (aC a m) (r • η)‖ₑ ^ 2 := by
      intro m
      have e : b m = 𝓕 (fun x => (molG T (expW h) h m : R3 → ℂ) x - aC a m x) (r • η) +
          𝓕 (aC a m) (r • η) := by
        rw [fourier_sub_int (integrable_molG T hh hB hR m) (integrable_aC hh hR hw ha m)]
        simp [b]
      rw [e]; exact W12LowPiecesHS3D.enorm_add_sq_le _ _
    have hws := wG_mul_sq_le hT η
    have hsum : ENNReal.ofReal (‖η‖ ^ 2) * ∑ m, ‖b m‖ₑ ^ 2 ≤
        ∑ m, (ENNReal.ofReal (‖η‖ ^ 2) * (2 * D m η) +
          2 * (ENNReal.ofReal (‖η‖ ^ 2) * ‖𝓕 (aC a m) (r • η)‖ₑ ^ 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      calc ENNReal.ofReal (‖η‖ ^ 2) * ‖b m‖ₑ ^ 2
          ≤ ENNReal.ofReal (‖η‖ ^ 2) * (2 * D m η + 2 * ‖𝓕 (aC a m) (r • η)‖ₑ ^ 2) :=
            mul_le_mul' le_rfl (hb m)
        _ = _ := by ring
    calc wG T η * qSrc V (molG T (expW h) h) η
        ≤ wG T η * (2 * ‖𝓕 (V : R3 → ℂ) (r • η)‖ₑ ^ 2 +
            2 * (3 * ENNReal.ofReal (‖η‖ ^ 2) * ∑ m, ‖b m‖ₑ ^ 2)) := mul_le_mul' le_rfl hq
      _ = 2 * X η + 6 * (wG T η * (ENNReal.ofReal (‖η‖ ^ 2) * ∑ m, ‖b m‖ₑ ^ 2)) := by
          simp only [X]; ring
      _ ≤ 2 * X η + 6 * (wG T η * ∑ m, (ENNReal.ofReal (‖η‖ ^ 2) * (2 * D m η) +
            2 * (ENNReal.ofReal (‖η‖ ^ 2) * ‖𝓕 (aC a m) (r • η)‖ₑ ^ 2))) := by gcongr
      _ = 2 * X η + 12 * ∑ m, ((wG T η * ENNReal.ofReal (‖η‖ ^ 2)) * D m η + C m η) := by
          simp only [C, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ 2 * X η + 12 * ∑ m, (D m η + C m η) := by
          gcongr with m
          calc (wG T η * ENNReal.ofReal (‖η‖ ^ 2)) * D m η ≤ 1 * D m η :=
                mul_le_mul' hws le_rfl
            _ = D m η := one_mul _
  rw [gammaW_eq_wG]
  refine (lintegral_mono pt).trans (le_of_eq ?_)
  rw [lintegral_add_left (hXm.const_mul 2), lintegral_const_mul _ hXm,
    lintegral_const_mul' _ _ (by simp),
    lintegral_finsetSum (f := fun m a => D m a + C m a) _
      fun m _ => (hDm m).add (hCm m)]
  congr 2
  refine Finset.sum_congr rfl fun m _ => lintegral_add_left (hDm m) _

end Split

/-! ## Section 2: `Γ` and the averaged source bound at the full potential -/

section FullV

variable {h : R3 → ℝ} {a : R3 → R3} {B R : ℝ} {ω : ℝ → ℝ}

/-- **Piece X at `molV`**: `∫ w_T |V̂_T(η/2π)|² ≤ T⁻¹ M² ρ₂² J + (Tρ₂)⁻¹ (2π)³ vMax M`,
`M = vgMass ≥ ‖V_T‖₁`, `vMax ≥ |V_T|`. -/
theorem lintegral_wG_fourier_molV_le (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume)
    (hωm : Monotone ω) (hω0 : ∀ t, 0 ≤ ω t)
    (hω : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a (x - z) - a x‖ ^ 2) ≤
      ENNReal.ofReal (ω ‖z‖ ^ 2))
    {T ρ₂ : ℝ} (hT : 1 ≤ T) (hρ₂ : 0 < ρ₂) :
    ∫⁻ η, wG T η * ‖𝓕 (molV T (expW h) h : R3 → ℂ) ((2 * π)⁻¹ • η)‖ₑ ^ 2 ≤
      ENNReal.ofReal (T⁻¹ * vgMass B (∫ y, ‖a y‖ ^ 2) ω T ^ 2 * ρ₂ ^ 2 * ballJ.toReal +
        (T * ρ₂)⁻¹ * ((2 * π) ^ 3 * (vMax B T * vgMass B (∫ y, ‖a y‖ ^ 2) ω T))) := by
  have hT0 : 0 < T := by linarith
  have hVi := integrable_molV T hh hB hR
  have hV2 := memLp_two_of_Linf (molV T (expW h) h) hVi
  set M := ∫ x, ‖(molV T (expW h) h : R3 → ℂ) x‖ with hMdef
  set Mv := vgMass B (∫ y, ‖a y‖ ^ 2) ω T
  have hM0 : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hM : M ≤ Mv := integral_norm_molV_le hh hB hR hw ha hωm hω0 hω hT
  have hL := lintegral_wG_fourier_le hVi hV2 hT0 hρ₂
  have hvm := vMax_nonneg B T
  have hsq : ∫⁻ x, ‖(molV T (expW h) h : R3 → ℂ) x‖ₑ ^ 2 ≤ ENNReal.ofReal (vMax B T * M) := by
    rw [ENNReal.ofReal_mul hvm, hMdef, ofReal_integral_norm_eq_lintegral_eNorm hVi,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [norm_molV_ae_le hh hB hR hw hT] with x hx
    rw [sq]
    refine mul_le_mul' ?_ le_rfl
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hx
  set J := ballJ.toReal with hJdef
  have hJ0 : 0 ≤ J := ENNReal.toReal_nonneg
  have hJ : ballJ = ENNReal.ofReal J := (ENNReal.ofReal_toReal ballJ_lt_top.ne).symm
  have hMv : 0 ≤ Mv := hM0.trans hM
  refine hL.trans ?_
  calc ENNReal.ofReal (T⁻¹ * M ^ 2) * (ENNReal.ofReal (ρ₂ ^ 2) * ballJ) +
        ENNReal.ofReal (T * ρ₂)⁻¹ * (ENNReal.ofReal ((2 * π) ^ 3) *
          ∫⁻ x, ‖(molV T (expW h) h : R3 → ℂ) x‖ₑ ^ 2)
      ≤ ENNReal.ofReal (T⁻¹ * M ^ 2) * (ENNReal.ofReal (ρ₂ ^ 2) * ENNReal.ofReal J) +
        ENNReal.ofReal (T * ρ₂)⁻¹ * (ENNReal.ofReal ((2 * π) ^ 3) *
          ENNReal.ofReal (vMax B T * M)) := by
        rw [hJ]; gcongr
    _ = ENNReal.ofReal (T⁻¹ * M ^ 2 * (ρ₂ ^ 2 * J) +
          (T * ρ₂)⁻¹ * ((2 * π) ^ 3 * (vMax B T * M))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e2 : T⁻¹ * M ^ 2 * (ρ₂ ^ 2 * J) = T⁻¹ * M ^ 2 * ρ₂ ^ 2 * J := by ring
        rw [e2]
        gcongr

/-- The `Γ` bound at the full potential `molV` (`gamOmega` with the `V_g` piece replaced). -/
def gamOmegaV (B A : ℝ) (ω : ℝ → ℝ) (T ρ₁ ρ₂ : ℝ) : ℝ :=
  2 * (T⁻¹ * vgMass B A ω T ^ 2 * ρ₂ ^ 2 * ballJ.toReal +
      (T * ρ₂)⁻¹ * ((2 * π) ^ 3 * (vMax B T * vgMass B A ω T))) +
    12 * (3 * ((2 * π) ^ 3 * gL2 B ω T +
      (ρ₁ / T * ((2 * π) ^ 3 * A) + 3 * ((2 * π) ^ 3 * ω (4 / ρ₁) ^ 2))))

theorem gamOmegaV_nonneg (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume)
    (hωm : Monotone ω) (hω0 : ∀ t, 0 ≤ ω t)
    (hω : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a (x - z) - a x‖ ^ 2) ≤
      ENNReal.ofReal (ω ‖z‖ ^ 2))
    {T ρ₁ ρ₂ : ℝ} (hT : 1 ≤ T) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    0 ≤ gamOmegaV B (∫ y, ‖a y‖ ^ 2) ω T ρ₁ ρ₂ := by
  have hT0 : 0 < T := by linarith
  have hA0 : 0 ≤ ∫ y, ‖a y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hvg : 0 ≤ vgMass B (∫ y, ‖a y‖ ^ 2) ω T :=
    (integral_nonneg fun _ => norm_nonneg _).trans
      (integral_norm_molV_le hh hB hR hw ha hωm hω0 hω hT)
  have hg : 0 ≤ gL2 B ω T := gL2_nonneg B ω T
  have hvm := vMax_nonneg B T
  have hJ : 0 ≤ ballJ.toReal := ENNReal.toReal_nonneg
  unfold gamOmegaV
  positivity

/-- **`Γ_T(V_T + div G_T) ≤ gamOmegaV`**, the full mollified potential. -/
theorem gammaW_qSrc_molV_le (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume)
    (hωm : Monotone ω) (hω0 : ∀ t, 0 ≤ ω t)
    (hω : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a (x - z) - a x‖ ^ 2) ≤
      ENNReal.ofReal (ω ‖z‖ ^ 2))
    {T ρ₁ ρ₂ : ℝ} (hT : 1 ≤ T) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    gammaW T (qSrc (molV T (expW h) h) (molG T (expW h) h)) ≤
      ENNReal.ofReal (gamOmegaV B (∫ y, ‖a y‖ ^ 2) ω T ρ₁ ρ₂) := by
  have hT0 : 0 < T := by linarith
  obtain ⟨-, hc, -⟩ := gamOmega_nonneg hh hB hR hw ha hωm hω0 hω hT hρ₁ hρ₂
  have hA0 : 0 ≤ ∫ y, ‖a y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hvg : 0 ≤ vgMass B (∫ y, ‖a y‖ ^ 2) ω T :=
    (integral_nonneg fun _ => norm_nonneg _).trans
      (integral_norm_molV_le hh hB hR hw ha hωm hω0 hω hT)
  have hvm := vMax_nonneg B T
  have hJ0 : 0 ≤ ballJ.toReal := ENNReal.toReal_nonneg
  have hx : 0 ≤ T⁻¹ * vgMass B (∫ y, ‖a y‖ ^ 2) ω T ^ 2 * ρ₂ ^ 2 * ballJ.toReal +
      (T * ρ₂)⁻¹ * ((2 * π) ^ 3 * (vMax B T * vgMass B (∫ y, ‖a y‖ ^ 2) ω T)) := by positivity
  have hd : 0 ≤ (2 * π) ^ 3 * gL2 B ω T := mul_nonneg (by positivity) (gL2_nonneg B ω T)
  have hX := lintegral_wG_fourier_molV_le hh hB hR hw ha hωm hω0 hω hT hρ₂
  have hS : ∑ m, ((∫⁻ η, ‖𝓕 (fun x => (molG T (expW h) h m : R3 → ℂ) x - aC a m x)
        ((2 * π)⁻¹ • η)‖ₑ ^ 2) +
        ∫⁻ η, wG T η * ENNReal.ofReal (‖η‖ ^ 2) * ‖𝓕 (aC a m) ((2 * π)⁻¹ • η)‖ₑ ^ 2) ≤
      ∑ _m : Fin 3, (ENNReal.ofReal ((2 * π) ^ 3 * gL2 B ω T) +
        ENNReal.ofReal (ρ₁ / T * ((2 * π) ^ 3 * ∫ y, ‖a y‖ ^ 2) +
          3 * ((2 * π) ^ 3 * ω (4 / ρ₁) ^ 2))) :=
    Finset.sum_le_sum fun m _ => add_le_add
      (lintegral_fourier_molG_sub_le hh hB hR hw ha hωm hω0 hω m hT)
      (lintegral_wG_sq_fourier_aC_le hh hR hw ha hωm hω0 hω m hT0 hρ₁)
  refine (gammaW_qSrc_le_split_of hh hB hR hw ha hT0 _ (integrable_molV T hh hB hR)).trans ?_
  refine (add_le_add (mul_le_mul_right hX _) (mul_le_mul_right hS _)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_add hd hc,
    nsmul_eq_mul]
  unfold gamOmegaV
  rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) hx)
      (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (add_nonneg hd hc))),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 12),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- The averaged source majorant at the full potential (`srcBnd` with `V_g` replaced by `V_T`). -/
def srcBndV (T : ℝ) (h : R3 → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (248832 / π) * (2 * gammaW T (qSrc (molV T (expW h) h) (molG T (expW h) h)) +
    ENNReal.ofReal (288 * T ^ 2) *
      (ENNReal.ofReal ((2 * π) ^ 3) * ∫⁻ x, ‖molR T (expW h) h x‖ₑ ^ 2))

variable {η₀ : R3 → ℝ} {η : R3 → ℂ}

/-- **Averaged source bound at `molV`** (any cut-off pair with `η₀ η = 1` on `B_{R+1}`). -/
theorem avg_srcHS_le_srcBndV (h0 : Continuous η₀) (hη : Continuous η) (hηc : HasCompactSupport η)
    (h01 : ∀ x, |η₀ x| ≤ 1) (hη1 : ∀ x, ‖η x‖ ≤ 1)
    (hcut : ∀ x, ‖x‖ ≤ R + 1 → (η₀ x : ℂ) * η x = 1)
    (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B) (hR : ∀ y, R < ‖y‖ → h y = 0)
    {T : ℝ} (hT : 0 < T) (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0) :
    avgT T (fun τ => dirAvg (W12SourceBound3D.srcHS
      (srcWeight η₀ η (molR T (expW h) h) (molV T (expW h) h) (molG T (expW h) h) τ) τ) F e3) ≤
      srcBndV T h := by
  refine (avg_srcHS_srcWeight_le _ _ _ h0 hη hηc hT F he3 h13 h23).trans ?_
  have hfar := molCoef_far T hh hB hR
  have hq : (fun v => ‖qHat η₀ η (molV T (expW h) h) (molG T (expW h) h) v‖ₑ ^ 2) =
      qSrc (molV T (expW h) h) (molG T (expW h) h) := by
    funext v
    refine enorm_qHat_sq_eq _ _ ?_ (fun m => ?_) v
    · filter_upwards [hfar] with x hx
      by_cases hxR : ‖x‖ ≤ R + 1
      · exact Or.inl (hcut x hxR)
      · exact Or.inr (hx (not_le.1 hxR)).2.1
    · filter_upwards [hfar] with x hx
      by_cases hxR : ‖x‖ ≤ R + 1
      · exact Or.inl (hcut x hxR)
      · exact Or.inr ((hx (not_le.1 hxR)).2.2 m)
  rw [hq, srcBndV]
  gcongr
  exact lintegral_rHat_sq_le h0 hη h01 hη1 _ (integrable_molR T hh hB hR)

/-- The explicit source majorant at `molV`. -/
def srcOmegaV (B A : ℝ) (ω : ℝ → ℝ) (T ρ₁ ρ₂ : ℝ) : ℝ :=
  248832 / π * (2 * gamOmegaV B A ω T ρ₁ ρ₂ +
    288 * (2 * π) ^ 3 * (81 * (2 * Real.exp (4 * B)) ^ 2 * ω T⁻¹ ^ 2))

theorem srcOmegaV_nonneg (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume)
    (hωm : Monotone ω) (hω0 : ∀ t, 0 ≤ ω t)
    (hω : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a (x - z) - a x‖ ^ 2) ≤
      ENNReal.ofReal (ω ‖z‖ ^ 2))
    {T ρ₁ ρ₂ : ℝ} (hT : 1 ≤ T) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    0 ≤ srcOmegaV B (∫ y, ‖a y‖ ^ 2) ω T ρ₁ ρ₂ := by
  have := gamOmegaV_nonneg hh hB hR hw ha hωm hω0 hω hT hρ₁ hρ₂
  unfold srcOmegaV
  positivity

/-- **`srcBndV ≤ srcOmegaV`**. -/
theorem srcBndV_le (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume)
    (hωm : Monotone ω) (hω0 : ∀ t, 0 ≤ ω t)
    (hω : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a (x - z) - a x‖ ^ 2) ≤
      ENNReal.ofReal (ω ‖z‖ ^ 2))
    {T ρ₁ ρ₂ : ℝ} (hT : 1 ≤ T) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    srcBndV T h ≤ ENNReal.ofReal (srcOmegaV B (∫ y, ‖a y‖ ^ 2) ω T ρ₁ ρ₂) := by
  have hT0 : 0 < T := by linarith
  have hg := gammaW_qSrc_molV_le hh hB hR hw ha hωm hω0 hω hT hρ₁ hρ₂
  have hg0 := gamOmegaV_nonneg hh hB hR hw ha hωm hω0 hω hT hρ₁ hρ₂
  have hr := sq_mul_integral_norm_sq_molR_le_omega hh hB hR hw ha hωm hω0 hω hT
  have hX : 0 ≤ ∫ x, ‖molR T (expW h) h x‖ ^ 2 := integral_nonneg fun _ => by positivity
  unfold srcBndV srcOmegaV
  rw [lintegral_enorm_sq_eq (memLp_two_of_Linf _ (integrable_molR T hh hB hR)),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 248832 / π)]
  gcongr
  have hr0 : 0 ≤ 288 * (2 * π) ^ 3 * (81 * (2 * Real.exp (4 * B)) ^ 2 * ω T⁻¹ ^ 2) := by positivity
  rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) hg0) hr0,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  refine add_le_add (mul_le_mul_of_nonneg_left hg (by positivity)) (ENNReal.ofReal_le_ofReal ?_)
  have : 288 * T ^ 2 * ((2 * π) ^ 3 * ∫ x, ‖molR T (expW h) h x‖ ^ 2) =
      288 * (2 * π) ^ 3 * (T ^ 2 * ∫ x, ‖molR T (expW h) h x‖ ^ 2) := by ring
  rw [this]
  gcongr

end FullV

/-! ## Section 3: the data-error constant as a function of the frame -/

section Frame

variable {L δ N₁ N₂ w₁ w₂ I : ℝ}

/-- The `srcPlus` size of medium `h` in the frame `F'` (full potential `molV`, cut-off `η₀`). -/
def srcSP (η₀ : R3 → ℝ) (T τ : ℝ) (F' : HabFrame) (e3' : R3) (h : R3 → ℝ) : ℝ≥0∞ :=
  W12SourceBound3D.srcHS (srcWeight η₀ (fun x => (η₀ x : ℂ)) (molR T (expW h) h)
    (molV T (expW h) h) (molG T (expW h) h) τ) τ F' e3'

/-- The `srcMinus` size of medium `h` (frame `F'.neg`, cut-off `conj η₀`). -/
def srcSM (η₀ : R3 → ℝ) (T τ : ℝ) (F' : HabFrame) (e3' : R3) (h : R3 → ℝ) : ℝ≥0∞ :=
  W12SourceBound3D.srcHS (srcWeight η₀ (fun x => conj (η₀ x : ℂ)) (molR T (expW h) h)
    (molV T (expW h) h) (molG T (expW h) h) τ) τ F'.neg e3'

/-- **The data-error constant of the rotated frame `(F.map U⁻¹, U⁻¹ e3)`** at `τ`: `⊤` when a
source size is infinite, else `dataErrD` with `M₁ = (2π)⁻³ srcSP h₁`, `M₂ = (2π)⁻³ srcSM h₂`. -/
def dataErrDd (η₀ : R3 → ℝ) (B T L δ N₁ N₂ I : ℝ) (h₁ h₂ : R3 → ℝ) (F : HabFrame) (e3 : R3)
    (τ : ℝ) (U : Rot) : ℝ≥0∞ :=
  if srcSP η₀ T τ (F.map (rotU U).symm) ((rotU U).symm e3) h₁ = ⊤ ∨
      srcSM η₀ T τ (F.map (rotU U).symm) ((rotU U).symm e3) h₂ = ⊤ then ⊤
  else ENNReal.ofReal (dataErrD τ L δ N₁ N₂ (2 * molC B) (2 * molC B)
    (ENNReal.ofReal ((2 * π) ^ 3)⁻¹ *
      srcSP η₀ T τ (F.map (rotU U).symm) ((rotU U).symm e3) h₁).toReal
    (ENNReal.ofReal ((2 * π) ^ 3)⁻¹ *
      srcSM η₀ T τ (F.map (rotU U).symm) ((rotU U).symm e3) h₂).toReal I)

theorem measurable_srcSP {η₀ : R3 → ℝ} (h0 : Continuous η₀) (h0c : HasCompactSupport η₀)
    (T : ℝ) (h : R3 → ℝ) (F : HabFrame) (e3 : R3) :
    Measurable fun p : ℝ × Rot => srcSP η₀ T p.1 (F.map (rotU p.2).symm) ((rotU p.2).symm e3) h :=
  measurable_srcHS_srcWeight_rot _ _ _ h0 (Complex.continuous_ofReal.comp h0)
    (h0c.comp_left Complex.ofReal_zero) F e3

theorem measurable_srcSM {η₀ : R3 → ℝ} (h0 : Continuous η₀) (h0c : HasCompactSupport η₀)
    (T : ℝ) (h : R3 → ℝ) (F : HabFrame) (e3 : R3) :
    Measurable fun p : ℝ × Rot => srcSM η₀ T p.1 (F.map (rotU p.2).symm) ((rotU p.2).symm e3) h :=
  measurable_srcHS_srcWeight_rot_neg _ _ _ h0 (Complex.continuous_ofReal.comp h0)
    (h0c.comp_left Complex.ofReal_zero) F e3

theorem measurable_dataErrD :
    Measurable fun q : ℝ × ℝ × ℝ => dataErrD q.1 L δ N₁ N₂ w₁ w₂ q.2.1 q.2.2 I := by
  unfold dataErrD jetC jetK aR bR lowB
  fun_prop

theorem measurable_dataErrDd {η₀ : R3 → ℝ} (h0 : Continuous η₀) (h0c : HasCompactSupport η₀)
    (B T L δ N₁ N₂ I : ℝ) (h₁ h₂ : R3 → ℝ) (F : HabFrame) (e3 : R3) :
    Measurable (Function.uncurry (dataErrDd η₀ B T L δ N₁ N₂ I h₁ h₂ F e3)) := by
  set f₁ : ℝ × Rot → ℝ≥0∞ := fun p =>
    srcSP η₀ T p.1 (F.map (rotU p.2).symm) ((rotU p.2).symm e3) h₁ with hf₁
  set f₂ : ℝ × Rot → ℝ≥0∞ := fun p =>
    srcSM η₀ T p.1 (F.map (rotU p.2).symm) ((rotU p.2).symm e3) h₂ with hf₂
  have m₁ : Measurable f₁ := measurable_srcSP h0 h0c T h₁ F e3
  have m₂ : Measurable f₂ := measurable_srcSM h0 h0c T h₂ F e3
  set c := ENNReal.ofReal ((2 * π) ^ 3)⁻¹
  have hs : MeasurableSet {p : ℝ × Rot | f₁ p = ⊤ ∨ f₂ p = ⊤} :=
    (m₁ (measurableSet_singleton ⊤)).union (m₂ (measurableSet_singleton ⊤))
  have hq : Measurable fun p : ℝ × Rot => (p.1, (c * f₁ p).toReal, (c * f₂ p).toReal) :=
    measurable_fst.prodMk ((m₁.const_mul _).ennreal_toReal.prodMk
      (m₂.const_mul _).ennreal_toReal)
  have hd : Measurable fun q : ℝ × ℝ × ℝ => ENNReal.ofReal (dataErrD q.1 L δ N₁ N₂
      (2 * molC B) (2 * molC B) q.2.1 q.2.2 I) :=
    ENNReal.measurable_ofReal.comp measurable_dataErrD
  have hv := hd.comp hq
  have e : Function.uncurry (dataErrDd η₀ B T L δ N₁ N₂ I h₁ h₂ F e3) =
      {p : ℝ × Rot | f₁ p = ⊤ ∨ f₂ p = ⊤}.piecewise (fun _ => ⊤)
        ((fun q : ℝ × ℝ × ℝ => ENNReal.ofReal (dataErrD q.1 L δ N₁ N₂
          (2 * molC B) (2 * molC B) q.2.1 q.2.2 I)) ∘
          fun p : ℝ × Rot => (p.1, (c * f₁ p).toReal, (c * f₂ p).toReal)) := by
    funext p
    simp only [Function.uncurry, dataErrDd, Set.piecewise, Set.mem_ofPred_eq, hf₁, hf₂, c,
      Function.comp]
  rw [e]
  exact measurable_const.piecewise hs hv

end Frame

section HD

variable {h₁ h₂ : R3 → ℝ} {R₀ B T : ℝ}

theorem dataErrD_nonneg {τ L δ N₁ N₂ w₁ w₂ M₁ M₂ I : ℝ} (hδ0 : 0 ≤ δ) :
    0 ≤ dataErrD τ L δ N₁ N₂ w₁ w₂ M₁ M₂ I := by
  unfold dataErrD; positivity

set_option maxHeartbeats 1600000 in
-- one frame: the two `srcHS` Bessel bounds feed `frameDataBound_of_dataErr`
/-- **The `hD` of SB6c.** For every `τ ∈ [T, 2T]`, every rotated frame `(F.map U⁻¹, U⁻¹ e3)` and
every piece data `P` with `P.η = η₀` and `HabRealise6`, if `dataErrDd τ U ≠ ⊤` then
`FrameDataBound … (dataErrDd τ U).toReal`. -/
theorem frameDataBound_dataErrDd
    (hh₁ : MemLp h₁ 2 volume) (hB₁ : ∀ x, |h₁ x| ≤ B) (hR₁ : ∀ y, R₀ < ‖y‖ → h₁ y = 0)
    (hh₂ : MemLp h₂ 2 volume) (hB₂ : ∀ x, |h₂ x| ≤ B) (hR₂ : ∀ y, R₀ < ‖y‖ → h₂ y = 0)
    (hT : 1 ≤ T) (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0)
    {η₀ : R3 → ℝ} (hone : ∀ x, ‖x‖ ≤ R₀ + 1 → η₀ x = 1)
    {L c_min C_max : ℝ} (hL : 0 < L) (hLR : 2 * (R₀ + 2) ≤ L) (hc_min : 0 < c_min)
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 (expW h₁))}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 (expW h₂))}
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : HasWeakDtNDistLe hL hc_min hE₁ hE₂ δ)
    {N₁ N₂ : ℝ} (hN₁ : IsCut (molChi T h₁) N₁) (hN₂ : IsCut (molChi T h₂) N₂)
    (τ : ℝ) (hτ : τ ∈ Icc T (2 * T)) (U : Rot) (P : PieceData τ (F.map (rotU U).symm))
    (hPη : P.η = η₀) (hR6 : HabRealise6 τ (F.map (rotU U).symm) P.Φ P.DΦ)
    (hfin : dataErrDd η₀ B T L δ N₁ N₂ (∫ x, (boxBump hL x) ^ 2) h₁ h₂ F e3 τ U ≠ ⊤) :
    FrameDataBound hh₁ hB₁ hh₂ hB₂ hT hτ P (norm_rot_e3 he3 U)
      (dataErrDd η₀ B T L δ N₁ N₂ (∫ x, (boxBump hL x) ^ 2) h₁ h₂ F e3 τ U).toReal := by
  subst hPη
  have hτ0 : 0 < τ := zero_lt_one.trans_le (hT.trans hτ.1)
  unfold dataErrDd at hfin ⊢
  split_ifs at hfin ⊢ with hS
  · exact absurd rfl hfin
  rw [not_or] at hS
  rw [ENNReal.toReal_ofReal (dataErrD_nonneg hδ0)]
  have he3' := norm_rot_e3 he3 U
  have h13' := inner_rot_e1 h13 U
  have h23' := inner_rot_e2 h23 U
  have hM₁ := besselBound_srcPlus_srcHS (F.map (rotU U).symm) hτ0 (continuous_ηC P)
    (hasCompactSupport_ηC P) he3' h13' h23' (molR T (expW h₁) h₁) (molV T (expW h₁) h₁)
    (molG T (expW h₁) h₁) P.hη P.hηc hR6 P.hLφ P.hLd hS.1
  have hM₂ := besselBound_srcMinus_srcHS (F.map (rotU U).symm) hτ0 (continuous_ηC P)
    (hasCompactSupport_ηC P) he3' h13' h23' (molR T (expW h₂) h₂) (molV T (expW h₂) h₂)
    (molG T (expW h₂) h₂) P.hη P.hηc hR6 P.hLφ P.hLd hS.2
  exact frameDataBound_of_dataErr hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ hT hτ he3' h13' h23' P hR6 hone hL hLR
    hc_min hδ0 hδ hN₁ hN₂ hM₁ hM₂

end HD

/-! ## Section 4: the frame average of the data error -/

section Avg

/-- Window bound of the plane-wave and value-weight part of `jetK` (`τ ≤ 2T`). -/
def dataCoefA (T L δ N₁ N₂ : ℝ) : ℝ :=
  δ * (jetC (2 * T) N₁ L ^ 2 + jetC (2 * T) N₂ L ^ 2) * (4 * (((4 + 12 * T) ^ 2 + 108 * T ^ 2) *
    L ^ 3))

/-- Window bound of `aR` (`T ≤ τ ≤ 2T`). -/
def aBar (T I : ℝ) : ℝ := √(lowB (2 * T) 4 * I) + √2 / (4 * T)

/-- Window bound of `bR`. -/
def bBar (T I : ℝ) : ℝ := 4 * (2 * T) * √(lowB (2 * T) 4 * I) + √2

/-- Window bound of the coefficient of the source sizes. -/
def dataCoefB (B T L δ N₁ N₂ I : ℝ) : ℝ :=
  δ * (jetC (2 * T) N₁ L ^ 2 + jetC (2 * T) N₂ L ^ 2) *
    (2 * (((4 + 12 * T) ^ 2 * aBar T I ^ 2 + 3 * bBar T I ^ 2) * (2 * molC B) ^ 2))

theorem lowB_mono {τ τ' : ℝ} (h : τ ≤ τ') : lowB τ 4 ≤ lowB τ' 4 := by
  unfold lowB ballE
  gcongr

theorem dataCoefA_nonneg {T L δ N₁ N₂ : ℝ} (hδ : 0 ≤ δ) (hL : 0 ≤ L) :
    0 ≤ dataCoefA T L δ N₁ N₂ := by
  unfold dataCoefA; positivity

theorem dataCoefB_nonneg {B T L δ N₁ N₂ I : ℝ} (hδ : 0 ≤ δ) : 0 ≤ dataCoefB B T L δ N₁ N₂ I := by
  unfold dataCoefB; positivity

theorem amgm_bound {δ c₁ c₂ K₁ K₂ C : ℝ} (hδ : 0 ≤ δ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hC₁ : c₁ ≤ C) (hC₂ : c₂ ≤ C) :
    δ * (√(c₁ * K₁) * √(c₂ * K₂)) ≤ δ * (C * (K₁ + K₂)) := by
  have hx : 0 ≤ c₁ * K₁ := mul_nonneg hc₁ hK₁
  have hy : 0 ≤ c₂ * K₂ := mul_nonneg hc₂ hK₂
  have amgm : √(c₁ * K₁) * √(c₂ * K₂) ≤ c₁ * K₁ + c₂ * K₂ := by
    nlinarith [sq_nonneg (√(c₁ * K₁) - √(c₂ * K₂)), Real.sq_sqrt hx, Real.sq_sqrt hy,
      Real.sqrt_nonneg (c₁ * K₁), Real.sqrt_nonneg (c₂ * K₂)]
  have hCK : c₁ * K₁ + c₂ * K₂ ≤ C * (K₁ + K₂) := by
    linear_combination (mul_le_mul_of_nonneg_right hC₁ hK₁) +
      (mul_le_mul_of_nonneg_right hC₂ hK₂)
  exact mul_le_mul_of_nonneg_left (amgm.trans hCK) hδ

/-- **The pointwise window bound** `dataErrD ≤ A + B (M₁ + M₂)` on `τ ∈ [T, 2T]`. -/
theorem dataErrD_le_window {B T L δ N₁ N₂ I M₁ M₂ τ : ℝ} (hT : 0 < T) (hτ : τ ∈ Icc T (2 * T))
    (hL : 0 < L) (hδ : 0 ≤ δ) (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂) (hI : 0 ≤ I) (hM₁ : 0 ≤ M₁)
    (hM₂ : 0 ≤ M₂) :
    dataErrD τ L δ N₁ N₂ (2 * molC B) (2 * molC B) M₁ M₂ I ≤
      dataCoefA T L δ N₁ N₂ + dataCoefB B T L δ N₁ N₂ I * (M₁ + M₂) := by
  have hτ0 : 0 < τ := hT.trans_le hτ.1
  have habs : |τ| = τ := abs_of_pos hτ0
  have hτ2 : τ ≤ 2 * T := hτ.2
  -- the factors
  have hc : ∀ {N : ℝ}, 0 ≤ N → jetC τ N L ^ 2 ≤ jetC (2 * T) N L ^ 2 := fun {N} hN => by
    refine pow_le_pow_left₀ (jetC_nonneg hN) ?_ 2
    unfold jetC
    rw [habs, abs_of_pos (by linarith : (0 : ℝ) < 2 * T)]
    gcongr
  have hlow : lowB τ 4 * I ≤ lowB (2 * T) 4 * I := mul_le_mul_of_nonneg_right (lowB_mono hτ2) hI
  have hlow0 : 0 ≤ lowB τ 4 * I := mul_nonneg (lowB_nonneg hτ0 (by norm_num)) hI
  have ha0 : 0 ≤ aR τ I := by unfold aR; positivity
  have ha : aR τ I ≤ aBar T I := by
    unfold aR aBar
    gcongr
    exact hτ.1
  have hb0 : 0 ≤ bR τ I := by unfold bR; positivity
  have hb : bR τ I ≤ bBar T I := by
    unfold bR bBar
    gcongr
  have h6 : (4 + 6 * |τ|) ^ 2 ≤ (4 + 12 * T) ^ 2 := by
    rw [habs]; exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h27 : 27 * τ ^ 2 ≤ 108 * T ^ 2 := by nlinarith
  have hβ : (4 + 6 * |τ|) ^ 2 * aR τ I ^ 2 + 3 * bR τ I ^ 2 ≤
      (4 + 12 * T) ^ 2 * aBar T I ^ 2 + 3 * bBar T I ^ 2 := by
    gcongr
  have hw : 0 ≤ (2 * molC B) ^ 2 := sq_nonneg _
  have hK : ∀ {M : ℝ}, 0 ≤ M → 0 ≤ jetK τ (L ^ 3) (aR τ I) (bR τ I) ((2 * molC B) ^ 2 * M) :=
    fun {M} hM => by unfold jetK; positivity
  have hKsum : jetK τ (L ^ 3) (aR τ I) (bR τ I) ((2 * molC B) ^ 2 * M₁) +
      jetK τ (L ^ 3) (aR τ I) (bR τ I) ((2 * molC B) ^ 2 * M₂) ≤
      4 * (((4 + 12 * T) ^ 2 + 108 * T ^ 2) * L ^ 3) +
      2 * (((4 + 12 * T) ^ 2 * aBar T I ^ 2 + 3 * bBar T I ^ 2) * (2 * molC B) ^ 2) *
        (M₁ + M₂) := by
    unfold jetK
    have hL3 : 0 ≤ L ^ 3 := by positivity
    have hα : (4 + 6 * |τ|) ^ 2 + 27 * τ ^ 2 ≤ (4 + 12 * T) ^ 2 + 108 * T ^ 2 := add_le_add h6 h27
    have e1 := mul_le_mul_of_nonneg_right hα hL3
    have e2 := mul_le_mul_of_nonneg_right hβ (mul_nonneg hw hM₁)
    have e3 := mul_le_mul_of_nonneg_right hβ (mul_nonneg hw hM₂)
    linear_combination 4 * e1 + 2 * e2 + 2 * e3
  unfold dataErrD
  refine (amgm_bound hδ (sq_nonneg _) (sq_nonneg _) (hK hM₁) (hK hM₂) ((hc hN₁).trans
    (le_add_of_nonneg_right (sq_nonneg _))) ((hc hN₂).trans
    (le_add_of_nonneg_left (sq_nonneg _)))).trans ?_
  have hC0 : 0 ≤ jetC (2 * T) N₁ L ^ 2 + jetC (2 * T) N₂ L ^ 2 := by positivity
  calc δ * ((jetC (2 * T) N₁ L ^ 2 + jetC (2 * T) N₂ L ^ 2) *
        (jetK τ (L ^ 3) (aR τ I) (bR τ I) ((2 * molC B) ^ 2 * M₁) +
          jetK τ (L ^ 3) (aR τ I) (bR τ I) ((2 * molC B) ^ 2 * M₂)))
      ≤ δ * ((jetC (2 * T) N₁ L ^ 2 + jetC (2 * T) N₂ L ^ 2) *
        (4 * (((4 + 12 * T) ^ 2 + 108 * T ^ 2) * L ^ 3) +
          2 * (((4 + 12 * T) ^ 2 * aBar T I ^ 2 + 3 * bBar T I ^ 2) * (2 * molC B) ^ 2) *
            (M₁ + M₂))) := by gcongr
    _ = _ := by unfold dataCoefA dataCoefB; ring


theorem dataErrDd_le_of_ne_top {η₀ : R3 → ℝ} {B T L δ N₁ N₂ I : ℝ} {h₁ h₂ : R3 → ℝ}
    {F : HabFrame} {e3 : R3} (hT : 0 < T) {τ : ℝ} (hτ : τ ∈ Icc T (2 * T)) (U : Rot)
    (hL : 0 < L) (hδ : 0 ≤ δ) (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂) (hI : 0 ≤ I)
    (hf₁ : srcSP η₀ T τ (F.map (rotU U).symm) ((rotU U).symm e3) h₁ ≠ ⊤)
    (hf₂ : srcSM η₀ T τ (F.map (rotU U).symm) ((rotU U).symm e3) h₂ ≠ ⊤) :
    dataErrDd η₀ B T L δ N₁ N₂ I h₁ h₂ F e3 τ U ≤
      ENNReal.ofReal (dataCoefA T L δ N₁ N₂) + ENNReal.ofReal (dataCoefB B T L δ N₁ N₂ I) *
        (ENNReal.ofReal ((2 * π) ^ 3)⁻¹ *
          srcSP η₀ T τ (F.map (rotU U).symm) ((rotU U).symm e3) h₁ +
        ENNReal.ofReal ((2 * π) ^ 3)⁻¹ *
          srcSM η₀ T τ (F.map (rotU U).symm) ((rotU U).symm e3) h₂) := by
  set c := ENNReal.ofReal ((2 * π) ^ 3)⁻¹
  set S₁ := srcSP η₀ T τ (F.map (rotU U).symm) ((rotU U).symm e3) h₁
  set S₂ := srcSM η₀ T τ (F.map (rotU U).symm) ((rotU U).symm e3) h₂
  have hc1 : c * S₁ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf₁
  have hc2 : c * S₂ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf₂
  have hS : ¬ (S₁ = ⊤ ∨ S₂ = ⊤) := by rintro (h | h) <;> contradiction
  have e : dataErrDd η₀ B T L δ N₁ N₂ I h₁ h₂ F e3 τ U = ENNReal.ofReal (dataErrD τ L δ N₁ N₂
      (2 * molC B) (2 * molC B) (c * S₁).toReal (c * S₂).toReal I) := by
    unfold dataErrDd
    exact ite_eq_right hS
  rw [e]
  refine (ENNReal.ofReal_le_ofReal (dataErrD_le_window hT hτ hL hδ hN₁ hN₂ hI
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add (dataCoefA_nonneg hδ hL.le)
      (mul_nonneg (dataCoefB_nonneg hδ) (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)),
    ENNReal.ofReal_mul (dataCoefB_nonneg hδ),
    ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hc1, ENNReal.ofReal_toReal hc2]

/-- `∫ τ in [T, 2T], g = T · avgT T g`. -/
theorem lintegral_Icc_eq_mul_avgT {T : ℝ} (hT : 0 < T) (g : ℝ → ℝ≥0∞) :
    ∫⁻ τ in Icc T (2 * T), g τ = ENNReal.ofReal T * avgT T g := by
  unfold avgT
  rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hT).ne' ENNReal.ofReal_ne_top,
    one_mul]

/-- A function of `(τ, U)` with finite window average is finite for a.e. `τ` and then a.e. `U`. -/
theorem ae_ae_lt_top_of_avgT {T : ℝ} (hT : 0 < T) {f : ℝ × Rot → ℝ≥0∞} (hf : Measurable f)
    (hfin : avgT T (fun τ => ∫⁻ U, f (τ, U) ∂rotRho) ≠ ⊤) :
    ∀ᵐ τ ∂(volume.restrict (Icc T (2 * T))), ∀ᵐ U ∂rotRho, f (τ, U) < ⊤ := by
  have hm : Measurable fun τ => ∫⁻ U, f (τ, U) ∂rotRho := hf.lintegral_prod_right'
  have hI : ∫⁻ τ in Icc T (2 * T), (∫⁻ U, f (τ, U) ∂rotRho) ≠ ⊤ := by
    rw [lintegral_Icc_eq_mul_avgT hT]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  filter_upwards [ae_lt_top hm hI] with τ hτ
  exact ae_lt_top (hf.comp measurable_prodMk_left) hτ.ne

variable {h₁ h₂ : R3 → ℝ} {a₁ a₂ : R3 → R3} {B R₀ : ℝ} {ω₁ ω₂ : ℝ → ℝ}

/-- The explicit average majorant of the data error. -/
def dataOmega (B A₁ A₂ : ℝ) (ω₁ ω₂ : ℝ → ℝ) (T L δ N₁ N₂ I ρ₁ ρ₂ : ℝ) : ℝ :=
  dataCoefA T L δ N₁ N₂ + dataCoefB B T L δ N₁ N₂ I *
    (((2 * π) ^ 3)⁻¹ * srcOmegaV B A₁ ω₁ T ρ₁ ρ₂ + ((2 * π) ^ 3)⁻¹ * srcOmegaV B A₂ ω₂ T ρ₁ ρ₂)

set_option maxHeartbeats 1600000 in
-- the a.e. finite sources, the window bound and the averaged source bounds at `molV`
/-- **The averaged data error.** `𝔸_T 𝔼_U dataErrDd ≤ dataOmega`, explicit in `T, L, δ, N_j, B`,
`‖a_j‖₂²`, `ω_j`, `I = ∫ boxBump²` and the free radii `ρ₁, ρ₂`. -/
theorem avg_dataErrDd_le
    (hh₁ : MemLp h₁ 2 volume) (hB₁ : ∀ x, |h₁ x| ≤ B) (hR₁ : ∀ y, R₀ < ‖y‖ → h₁ y = 0)
    (hw₁ : HasWeakGrad h₁ a₁) (ha₁ : MemLp a₁ 2 volume)
    (hωm₁ : Monotone ω₁) (hω0₁ : ∀ t, 0 ≤ ω₁ t)
    (hω₁ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a₁ (x - z) - a₁ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₁ ‖z‖ ^ 2))
    (hh₂ : MemLp h₂ 2 volume) (hB₂ : ∀ x, |h₂ x| ≤ B) (hR₂ : ∀ y, R₀ < ‖y‖ → h₂ y = 0)
    (hw₂ : HasWeakGrad h₂ a₂) (ha₂ : MemLp a₂ 2 volume)
    (hωm₂ : Monotone ω₂) (hω0₂ : ∀ t, 0 ≤ ω₂ t)
    (hω₂ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a₂ (x - z) - a₂ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₂ ‖z‖ ^ 2))
    (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0)
    {η₀ : R3 → ℝ} (h0 : Continuous η₀) (h0c : HasCompactSupport η₀) (h01 : ∀ x, |η₀ x| ≤ 1)
    (hone : ∀ x, ‖x‖ ≤ R₀ + 1 → η₀ x = 1)
    {T L δ N₁ N₂ I ρ₁ ρ₂ : ℝ} (hT : 1 ≤ T) (hL : 0 < L) (hδ : 0 ≤ δ) (hN₁ : 0 ≤ N₁)
    (hN₂ : 0 ≤ N₂) (hI : 0 ≤ I) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    avgT T (fun τ => ∫⁻ U, dataErrDd η₀ B T L δ N₁ N₂ I h₁ h₂ F e3 τ U ∂rotRho) ≤
      ENNReal.ofReal (dataOmega B (∫ y, ‖a₁ y‖ ^ 2) (∫ y, ‖a₂ y‖ ^ 2) ω₁ ω₂ T L δ N₁ N₂ I
        ρ₁ ρ₂) := by
  have hT0 : 0 < T := by linarith
  set c := ENNReal.ofReal ((2 * π) ^ 3)⁻¹ with hcdef
  set f₁ : ℝ × Rot → ℝ≥0∞ := fun p =>
    srcSP η₀ T p.1 (F.map (rotU p.2).symm) ((rotU p.2).symm e3) h₁ with hf₁
  set f₂ : ℝ × Rot → ℝ≥0∞ := fun p =>
    srcSM η₀ T p.1 (F.map (rotU p.2).symm) ((rotU p.2).symm e3) h₂ with hf₂
  have m₁ : Measurable f₁ := measurable_srcSP h0 h0c T h₁ F e3
  have m₂ : Measurable f₂ := measurable_srcSM h0 h0c T h₂ F e3
  -- the two averaged sources
  have hηC : Continuous (fun x => (η₀ x : ℂ)) := Complex.continuous_ofReal.comp h0
  have hηCc : HasCompactSupport (fun x => (η₀ x : ℂ)) := h0c.comp_left Complex.ofReal_zero
  have hconj : Continuous (fun x => conj (η₀ x : ℂ)) := Complex.continuous_conj.comp hηC
  have hconjc : HasCompactSupport (fun x => conj (η₀ x : ℂ)) :=
    hηCc.comp_left (g := conj) (map_zero _)
  have hn1 : ∀ x, ‖(η₀ x : ℂ)‖ ≤ 1 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact h01 x
  have hn1' : ∀ x, ‖conj (η₀ x : ℂ)‖ ≤ 1 := fun x => by rw [RCLike.norm_conj]; exact hn1 x
  have hcut : ∀ x, ‖x‖ ≤ R₀ + 1 → (η₀ x : ℂ) * (η₀ x : ℂ) = 1 := fun x hx => by
    simp [hone x hx]
  have hcut' : ∀ x, ‖x‖ ≤ R₀ + 1 → (η₀ x : ℂ) * conj (η₀ x : ℂ) = 1 := fun x hx => by
    simp [hone x hx]
  have hn13 : inner ℝ F.neg.e1 e3 = 0 := by simp [HabFrame.neg, inner_neg_left, h13]
  have hn23 : inner ℝ F.neg.e2 e3 = 0 := by simp [HabFrame.neg, inner_neg_left, h23]
  have avg₁ : avgT T (fun τ => ∫⁻ U, f₁ (τ, U) ∂rotRho) ≤ srcBndV T h₁ :=
    avg_srcHS_le_srcBndV h0 hηC hηCc h01 hn1 hcut hh₁ hB₁ hR₁ hT0 F he3 h13 h23
  have avg₂ : avgT T (fun τ => ∫⁻ U, f₂ (τ, U) ∂rotRho) ≤ srcBndV T h₂ := by
    simp only [hf₂, srcSM]
    simp_rw [frame_map_neg]
    exact avg_srcHS_le_srcBndV h0 hconj hconjc h01 hn1' hcut' hh₂ hB₂ hR₂ hT0 F.neg he3
      hn13 hn23
  have hb₁ := srcBndV_le hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hT hρ₁ hρ₂
  have hb₂ := srcBndV_le hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂ hω0₂ hω₂ hT hρ₁ hρ₂
  have fin₁ := ae_ae_lt_top_of_avgT hT0 m₁ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (avg₁.trans hb₁))
  have fin₂ := ae_ae_lt_top_of_avgT hT0 m₂ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (avg₂.trans hb₂))
  set A := ENNReal.ofReal (dataCoefA T L δ N₁ N₂)
  set Bc := ENNReal.ofReal (dataCoefB B T L δ N₁ N₂ I)
  -- the a.e. window bound
  have key : avgT T (fun τ => ∫⁻ U, dataErrDd η₀ B T L δ N₁ N₂ I h₁ h₂ F e3 τ U ∂rotRho) ≤
      avgT T (fun τ => A + Bc * (c * ∫⁻ U, f₁ (τ, U) ∂rotRho + c * ∫⁻ U, f₂ (τ, U) ∂rotRho)) := by
    unfold avgT
    gcongr ?_ * ?_
    · exact le_rfl
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, fin₁, fin₂] with τ hτ h1 h2
    have hm₁ : Measurable fun U => f₁ (τ, U) := m₁.comp measurable_prodMk_left
    have hm₂ : Measurable fun U => f₂ (τ, U) := m₂.comp measurable_prodMk_left
    calc ∫⁻ U, dataErrDd η₀ B T L δ N₁ N₂ I h₁ h₂ F e3 τ U ∂rotRho
        ≤ ∫⁻ U, (A + Bc * (c * f₁ (τ, U) + c * f₂ (τ, U))) ∂rotRho := by
          refine lintegral_mono_ae ?_
          filter_upwards [h1, h2] with U hU1 hU2
          exact dataErrDd_le_of_ne_top hT0 hτ U hL hδ hN₁ hN₂ hI hU1.ne hU2.ne
      _ = A + Bc * (c * ∫⁻ U, f₁ (τ, U) ∂rotRho + c * ∫⁻ U, f₂ (τ, U) ∂rotRho) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left (hm₁.const_mul _),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine key.trans ?_
  have hg₁ : Measurable fun τ => ∫⁻ U, f₁ (τ, U) ∂rotRho := m₁.lintegral_prod_right'
  have hg₂ : Measurable fun τ => ∫⁻ U, f₂ (τ, U) ∂rotRho := m₂.lintegral_prod_right'
  rw [avgT_add_left measurable_const, avgT_const hT0, avgT_const_mul ENNReal.ofReal_ne_top,
    avgT_add_left (hg₁.const_mul _), avgT_const_mul ENNReal.ofReal_ne_top,
    avgT_const_mul ENNReal.ofReal_ne_top]
  have hs₁ := srcOmegaV_nonneg hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hT hρ₁ hρ₂
  have hs₂ := srcOmegaV_nonneg hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂ hω0₂ hω₂ hT hρ₁ hρ₂
  have hcp : (0 : ℝ) ≤ ((2 * π) ^ 3)⁻¹ := by positivity
  calc A + Bc * (c * avgT T (fun τ => ∫⁻ U, f₁ (τ, U) ∂rotRho) +
        c * avgT T (fun τ => ∫⁻ U, f₂ (τ, U) ∂rotRho))
      ≤ A + Bc * (c * ENNReal.ofReal (srcOmegaV B (∫ y, ‖a₁ y‖ ^ 2) ω₁ T ρ₁ ρ₂) +
        c * ENNReal.ofReal (srcOmegaV B (∫ y, ‖a₂ y‖ ^ 2) ω₂ T ρ₁ ρ₂)) := by
        gcongr
        · exact avg₁.trans hb₁
        · exact avg₂.trans hb₂
    _ = _ := by
        unfold dataOmega
        rw [ENNReal.ofReal_add (dataCoefA_nonneg hδ hL.le)
            (mul_nonneg (dataCoefB_nonneg hδ) (by positivity)),
          ENNReal.ofReal_mul (dataCoefB_nonneg hδ),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul hcp, ENNReal.ofReal_mul hcp]


/-- **`∫ boxBump² ≤ 36 π L³`**: the bump is in `[0, 1]` and vanishes off `B̄(0, 3L)`. -/
theorem integral_boxBump_sq_le {L : ℝ} (hL : 0 < L) :
    ∫ x, (boxBump hL x) ^ 2 ≤ 36 * π * L ^ 3 := by
  have hle : ∀ x, (boxBump hL x) ^ 2 ≤ (closedBall (0 : R3) (3 * L)).indicator 1 x := by
    intro x
    by_cases hx : x ∈ closedBall (0 : R3) (3 * L)
    · rw [indicator_of_mem hx, Pi.one_apply]
      exact (sq_le_one_iff_abs_le_one _).2 (abs_boxBump_le hL x)
    · rw [indicator_of_notMem hx, (boxBump hL).zero_of_le_dist]
      · norm_num
      · rw [Metric.mem_closedBall, not_le] at hx
        exact hx.le
  have hi : Integrable ((closedBall (0 : R3) (3 * L)).indicator (1 : R3 → ℝ)) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (measure_closedBall_lt_top).ne)
  calc ∫ x, (boxBump hL x) ^ 2 ≤ ∫ x, (closedBall (0 : R3) (3 * L)).indicator 1 x :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hi
          (Eventually.of_forall hle)
    _ = 36 * π * L ^ 3 := by
        rw [integral_indicator_one measurableSet_closedBall, Measure.real,
          EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
        ring

theorem dataOmega_mono_I {B A₁ A₂ : ℝ} {ω₁ ω₂ : ℝ → ℝ} {T L δ N₁ N₂ I I' ρ₁ ρ₂ : ℝ}
    (hT : 0 < T) (hδ : 0 ≤ δ) (hII : I ≤ I') (hs₁ : 0 ≤ srcOmegaV B A₁ ω₁ T ρ₁ ρ₂)
    (hs₂ : 0 ≤ srcOmegaV B A₂ ω₂ T ρ₁ ρ₂) :
    dataOmega B A₁ A₂ ω₁ ω₂ T L δ N₁ N₂ I ρ₁ ρ₂ ≤ dataOmega B A₁ A₂ ω₁ ω₂ T L δ N₁ N₂ I' ρ₁ ρ₂ := by
  have hlow : 0 ≤ lowB (2 * T) 4 := lowB_nonneg (by linarith) (by norm_num)
  have ha : aBar T I ≤ aBar T I' := by unfold aBar; gcongr
  have hb : bBar T I ≤ bBar T I' := by unfold bBar; gcongr
  have ha0 : 0 ≤ aBar T I := by unfold aBar; positivity
  have hb0 : 0 ≤ bBar T I := by unfold bBar; positivity
  unfold dataOmega dataCoefB
  gcongr

set_option maxHeartbeats 1600000 in
-- `avg_dataErrDd_le` at `I = ∫ boxBump²`, then `I ≤ 36 π L³`
/-- **The averaged data error at the box bump**, fully explicit:
`𝔸_T 𝔼_U dataErrDd ≤ dataOmega … (36 π L³) …`. -/
theorem avg_dataErrDd_le_box
    (hh₁ : MemLp h₁ 2 volume) (hB₁ : ∀ x, |h₁ x| ≤ B) (hR₁ : ∀ y, R₀ < ‖y‖ → h₁ y = 0)
    (hw₁ : HasWeakGrad h₁ a₁) (ha₁ : MemLp a₁ 2 volume)
    (hωm₁ : Monotone ω₁) (hω0₁ : ∀ t, 0 ≤ ω₁ t)
    (hω₁ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a₁ (x - z) - a₁ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₁ ‖z‖ ^ 2))
    (hh₂ : MemLp h₂ 2 volume) (hB₂ : ∀ x, |h₂ x| ≤ B) (hR₂ : ∀ y, R₀ < ‖y‖ → h₂ y = 0)
    (hw₂ : HasWeakGrad h₂ a₂) (ha₂ : MemLp a₂ 2 volume)
    (hωm₂ : Monotone ω₂) (hω0₂ : ∀ t, 0 ≤ ω₂ t)
    (hω₂ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a₂ (x - z) - a₂ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₂ ‖z‖ ^ 2))
    (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0)
    {η₀ : R3 → ℝ} (h0 : Continuous η₀) (h0c : HasCompactSupport η₀) (h01 : ∀ x, |η₀ x| ≤ 1)
    (hone : ∀ x, ‖x‖ ≤ R₀ + 1 → η₀ x = 1)
    {T L δ N₁ N₂ ρ₁ ρ₂ : ℝ} (hT : 1 ≤ T) (hL : 0 < L) (hδ : 0 ≤ δ) (hN₁ : 0 ≤ N₁)
    (hN₂ : 0 ≤ N₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    avgT T (fun τ => ∫⁻ U, dataErrDd η₀ B T L δ N₁ N₂ (∫ x, (boxBump hL x) ^ 2) h₁ h₂ F e3 τ U
      ∂rotRho) ≤
      ENNReal.ofReal (dataOmega B (∫ y, ‖a₁ y‖ ^ 2) (∫ y, ‖a₂ y‖ ^ 2) ω₁ ω₂ T L δ N₁ N₂
        (36 * π * L ^ 3) ρ₁ ρ₂) := by
  have hI : 0 ≤ ∫ x, (boxBump hL x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  refine (avg_dataErrDd_le hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂ hω0₂ hω₂
    F he3 h13 h23 h0 h0c h01 hone hT hL hδ hN₁ hN₂ hI hρ₁ hρ₂).trans
    (ENNReal.ofReal_le_ofReal ?_)
  exact dataOmega_mono_I (by linarith) hδ (integral_boxBump_sq_le hL)
    (srcOmegaV_nonneg hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hT hρ₁ hρ₂)
    (srcOmegaV_nonneg hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂ hω0₂ hω₂ hT hρ₁ hρ₂)

end Avg

end MathlibExt.Analysis.Scattering.W12StabFrameAvg3D
