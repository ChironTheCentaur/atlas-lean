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

end MathlibExt.Analysis.Scattering.W12StabFrameAvg3D
