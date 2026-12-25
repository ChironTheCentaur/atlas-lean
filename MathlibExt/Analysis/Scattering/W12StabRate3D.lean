/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12StabFrameErr3D
public import MathlibExt.Analysis.Scattering.W12StabGamma3D

/-!
# The averaged trace bound with explicit rates (CAL-STAB-ROUGH-W12, rung SB6b)

RC1's equal-data proof (`W12TraceDecayAssembly3D.w12TraceDecay_of_equalDtN`) shows
`𝔸_T 𝔼 ‖Q_T‖₁ → 0` qualitatively; the one non-quantitative choice is the fixed potential
`φ = W_{T₀}` of `exists_phiT`. Here `T₀ ≥ 1` is a **free second scale**, and both costs of `φ`
are made explicit:

* `hdotNegOneSq_le`: `‖s‖²_{Ḣ⁻¹} ≤ ‖s‖₁² J₂ + (2π)³ ‖s‖₂²`, `J₂ = ∫_{|ξ|<1} |ξ|⁻²`;
* `norm_molV_ae_le`: `|V_T| ≤ 3 e^{4B} (BκT)²`, and `hdotNegOneSq_phiT_le`:
  `‖W_{T₀}‖²_{Ḣ⁻¹} ≤ phiMass² J₂ + (2π)³ · 2 · 3e^{4B}(BκT₀)² · phiMass`;
* `integral_norm_vB_phiT_le`: `‖W_T − W_{T₀}‖₁ ≤ dVω(T) + dVω(T₀)`;
* `avgT_dirAvg_le_of_frameBound`: the quantitative form of `tendsto_avg_of_frameBound`, with the
  AM–GM weight `λ > 0` free;
* `avg_trNormQT_le` (headline): for **any two media** (no DtN hypothesis), under the data-error
  input `FrameDataBound … (D T)` (the only named input),
  `𝔸_T 𝔼 ‖Q_T‖₁ ≤ stabRate(…) + D T`, with `stabRate` an explicit real expression in
  `B, ‖a_j‖₂², ω_j, T, T₀, T', ρ₁, ρ₂, λ` and absolute constants.

Design note: `cal-stab-rough-w12/sb6/b/DESIGN_SB6b.md`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12StabRate3D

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

local notation "R3" => EuclideanSpace ℝ (Fin 3)
local notation "L2" => Lp ℂ 2 (volume : Measure R3)

/-! ## Section 1: the `Ḣ⁻¹` norm, quantitatively -/

/-- `J₂ = ∫_{|ξ|<1} |ξ|⁻²` (`= 4π`), an absolute constant. -/
def ballJ2 : ℝ≥0∞ := ∫⁻ ξ in Metric.ball (0 : R3) 1, ‖(‖ξ‖ ^ 2)⁻¹‖ₑ

theorem ballJ2_lt_top : ballJ2 < ⊤ := by
  have hg : IntegrableOn (fun ξ : R3 => (‖ξ‖ ^ 2)⁻¹) (Metric.ball 0 1) volume := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) (by simp) (by simp; norm_num)
      (Eventually.of_forall fun ξ => ?_) (by fun_prop)
    rw [one_mul, Real.rpow_neg (norm_nonneg _), Real.rpow_two, norm_inv, norm_pow, norm_norm]
  exact hg.hasFiniteIntegral

/-- **`‖s‖²_{Ḣ⁻¹} ≤ ‖s‖₁² J₂ + (2π)³ ‖s‖₂²`** (the split of `hdotNegOneSq_lt_top`, with sizes). -/
theorem hdotNegOneSq_le {s : R3 → ℂ} (h1 : Integrable s) (h2 : MemLp s 2 volume) :
    hdotNegOneSq s ≤ ENNReal.ofReal ((∫ x, ‖s x‖) ^ 2) * ballJ2 +
      ENNReal.ofReal ((2 * π) ^ 3) * ∫⁻ x, ‖s x‖ₑ ^ 2 := by
  set f : R3 → ℝ≥0∞ := fun ξ => (ENNReal.ofReal (‖ξ‖ ^ 2))⁻¹ * ‖planeFT s ξ‖ₑ ^ 2 with hf
  set M : ℝ := ∫ x, ‖s x‖
  have hball : ∫⁻ ξ in Metric.ball (0 : R3) 1, f ξ ≤ ENNReal.ofReal (M ^ 2) * ballJ2 := by
    have hle : ∀ᵐ ξ ∂(volume.restrict (Metric.ball (0 : R3) 1)),
        f ξ ≤ ENNReal.ofReal (M ^ 2) * ‖(‖ξ‖ ^ 2)⁻¹‖ₑ := by
      have h0 : ∀ᵐ ξ ∂(volume : Measure R3), ξ ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
      filter_upwards [ae_restrict_of_ae h0] with ξ hξ
      have hpos : 0 < ‖ξ‖ ^ 2 := by positivity
      rw [hf, ← ofReal_norm, norm_inv, norm_pow, norm_norm, ENNReal.ofReal_inv_of_pos hpos,
        mul_comm]
      show (ENNReal.ofReal (‖ξ‖ ^ 2))⁻¹ * ‖planeFT s ξ‖ₑ ^ 2 ≤ _
      gcongr
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (norm_pairFT_le s ξ) 2)
    calc ∫⁻ ξ in Metric.ball (0 : R3) 1, f ξ
        ≤ ∫⁻ ξ in Metric.ball (0 : R3) 1, ENNReal.ofReal (M ^ 2) * ‖(‖ξ‖ ^ 2)⁻¹‖ₑ :=
          lintegral_mono_ae hle
      _ = ENNReal.ofReal (M ^ 2) * ballJ2 :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hout : ∫⁻ ξ in (Metric.ball (0 : R3) 1)ᶜ, f ξ ≤
      ENNReal.ofReal ((2 * π) ^ 3) * ∫⁻ x, ‖s x‖ₑ ^ 2 := by
    have hle : ∀ ξ ∈ (Metric.ball (0 : R3) 1)ᶜ, f ξ ≤ ‖pairFT s ξ‖ₑ ^ 2 := by
      intro ξ hξ
      have h1' : 1 ≤ ‖ξ‖ := by simpa using hξ
      have : (ENNReal.ofReal (‖ξ‖ ^ 2))⁻¹ ≤ 1 := by
        rw [ENNReal.inv_le_one, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
      calc f ξ ≤ 1 * ‖planeFT s ξ‖ₑ ^ 2 := by
            show (ENNReal.ofReal (‖ξ‖ ^ 2))⁻¹ * ‖planeFT s ξ‖ₑ ^ 2 ≤ _; gcongr
        _ = _ := by rw [one_mul]; rfl
    calc ∫⁻ ξ in (Metric.ball (0 : R3) 1)ᶜ, f ξ
        ≤ ∫⁻ ξ in (Metric.ball (0 : R3) 1)ᶜ, ‖pairFT s ξ‖ₑ ^ 2 :=
          setLIntegral_mono' measurableSet_ball.compl hle
      _ ≤ ∫⁻ ξ, ‖pairFT s ξ‖ₑ ^ 2 := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal ((2 * π) ^ 3) * ∫⁻ x, ‖s x‖ₑ ^ 2 := lintegral_pairFT_sq h1 h2
  rw [hdotNegOneSq, ← lintegral_add_compl _ measurableSet_ball]
  exact add_le_add hball hout

/-! ## Section 2: the sizes of `φ = W_{T₀}` -/

section Phi

variable {h h₁ h₂ : R3 → ℝ} {a a₁ a₂ : R3 → R3} {B R : ℝ} {ω ω₁ ω₂ : ℝ → ℝ}

/-- The pointwise size `3 e^{4B} (BκT)²` of `V_T`. -/
def vMax (B T : ℝ) : ℝ := 3 * Real.exp (4 * B) * (B * molKap * T) ^ 2

theorem vMax_nonneg (B T : ℝ) : 0 ≤ vMax B T := by unfold vMax; positivity

/-- **`|V_T| ≤ 3 e^{4B} (BκT)²`** a.e.: `V_T = e^{2(h−H)} Σ (∂ₘH)²`, `|h|, |H| ≤ B`,
`|∂ₘH| ≤ BκT`. -/
theorem norm_molV_ae_le (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) {T : ℝ} (hT : 1 ≤ T) :
    ∀ᵐ x ∂(volume : Measure R3), ‖molV T (expW h) h x‖ ≤ vMax B T := by
  filter_upwards [ae_molV_eq T hh hB hR hw] with x e
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  have hE : Real.exp (2 * (h x - molH T h x)) ≤ Real.exp (4 * B) := by
    refine Real.exp_le_exp.2 ?_
    have h1 := hB x
    have h2 := abs_molH_le T hB x
    have := (abs_le.1 h1).2
    have := (abs_le.1 h2).1
    linarith
  have hS : ∑ m, molH T (gradComp a m) x ^ 2 ≤ 3 * (B * molKap * T) ^ 2 := by
    calc ∑ m, molH T (gradComp a m) x ^ 2 ≤ ∑ _m : Fin 3, (B * molKap * T) ^ 2 := by
          refine Finset.sum_le_sum fun m _ => ?_
          exact sq_le_sq' (abs_le.1 (abs_molH_gradComp_le hh hB hw m hT x)).1
            (abs_le.1 (abs_molH_gradComp_le hh hB hw m hT x)).2
      _ = _ := by simp
  rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
  unfold vMax
  calc Real.exp (2 * (h x - molH T h x)) * ∑ m, molH T (gradComp a m) x ^ 2
      ≤ Real.exp (4 * B) * (3 * (B * molKap * T) ^ 2) :=
        mul_le_mul hE hS (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le
    _ = _ := by ring

/-- **`‖V_T‖₁ ≤ vgMass`** (the bound of `integral_norm_molVg_le`, for `V_T` itself). -/
theorem integral_norm_molV_le (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume)
    (hωm : Monotone ω) (hω0 : ∀ t, 0 ≤ ω t)
    (hω : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a (x - z) - a x‖ ^ 2) ≤
      ENNReal.ofReal (ω ‖z‖ ^ 2))
    {T : ℝ} (hT : 1 ≤ T) :
    ∫ x, ‖molV T (expW h) h x‖ ≤ vgMass B (∫ y, ‖a y‖ ^ 2) ω T := by
  have h1 := integral_norm_molV_sub_le_omega hh hB hR hw ha hωm hω0 hω hT
  have h2 := integral_norm_limW_le ha
  have hV := integrable_molV T hh hB hR
  have hW := integrable_limW ha
  have hD : Integrable fun x => ‖molV T (expW h) h x - limW a x‖ := (hV.sub hW).norm
  have h3 : ∫ x, ‖molV T (expW h) h x‖ ≤
      ∫ x, (‖molV T (expW h) h x - limW a x‖ + ‖limW a x‖) := by
    refine integral_mono hV.norm (hD.add hW.norm) fun x => ?_
    calc ‖(molV T (expW h) h : R3 → ℂ) x‖ = ‖(molV T (expW h) h x - limW a x) + limW a x‖ := by
          rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  rw [integral_add hD hW.norm] at h3
  unfold vgMass
  linarith

/-- The `L¹` size of `φ = W_{T₀}`. -/
def phiMass (B A₁ A₂ : ℝ) (ω₁ ω₂ : ℝ → ℝ) (T₀ : ℝ) : ℝ := vgMass B A₁ ω₁ T₀ + vgMass B A₂ ω₂ T₀

/-- The `Ḣ⁻¹` size of `φ = W_{T₀}`: `phiMass² J₂ + (2π)³ · 2 vMax(T₀) · phiMass`. -/
def phiHdot (B A₁ A₂ : ℝ) (ω₁ ω₂ : ℝ → ℝ) (T₀ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (phiMass B A₁ A₂ ω₁ ω₂ T₀ ^ 2) * ballJ2 +
    ENNReal.ofReal ((2 * π) ^ 3) * ENNReal.ofReal (2 * vMax B T₀ * phiMass B A₁ A₂ ω₁ ω₂ T₀)

theorem phiHdot_ne_top (B A₁ A₂ : ℝ) (ω₁ ω₂ : ℝ → ℝ) (T₀ : ℝ) :
    phiHdot B A₁ A₂ ω₁ ω₂ T₀ ≠ ⊤ := by
  unfold phiHdot
  exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ballJ2_lt_top.ne,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩

variable (hh₁ : MemLp h₁ 2 volume) (hB₁ : ∀ x, |h₁ x| ≤ B) (hR₁ : ∀ y, R < ‖y‖ → h₁ y = 0)
  (hw₁ : HasWeakGrad h₁ a₁) (ha₁ : MemLp a₁ 2 volume)
  (hωm₁ : Monotone ω₁) (hω0₁ : ∀ t, 0 ≤ ω₁ t)
  (hω₁ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a₁ (x - z) - a₁ x‖ ^ 2) ≤ ENNReal.ofReal (ω₁ ‖z‖ ^ 2))
  (hh₂ : MemLp h₂ 2 volume) (hB₂ : ∀ x, |h₂ x| ≤ B) (hR₂ : ∀ y, R < ‖y‖ → h₂ y = 0)
  (hw₂ : HasWeakGrad h₂ a₂) (ha₂ : MemLp a₂ 2 volume)
  (hωm₂ : Monotone ω₂) (hω0₂ : ∀ t, 0 ≤ ω₂ t)
  (hω₂ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a₂ (x - z) - a₂ x‖ ^ 2) ≤ ENNReal.ofReal (ω₂ ‖z‖ ^ 2))

include hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂ hω0₂ hω₂ in
/-- **`‖W_{T₀}‖₁ ≤ phiMass`**. -/
theorem integral_norm_phiT_le {T₀ : ℝ} (hT₀ : 1 ≤ T₀) :
    ∫ x, ‖phiT T₀ h₁ h₂ x‖ ≤
      phiMass B (∫ y, ‖a₁ y‖ ^ 2) (∫ y, ‖a₂ y‖ ^ 2) ω₁ ω₂ T₀ := by
  have i₁ := integrable_molV T₀ hh₁ hB₁ hR₁
  have i₂ := integrable_molV T₀ hh₂ hB₂ hR₂
  have hle : ∫ x, ‖phiT T₀ h₁ h₂ x‖ ≤
      ∫ x, (‖molV T₀ (expW h₁) h₁ x‖ + ‖molV T₀ (expW h₂) h₂ x‖) := by
    refine integral_mono_ae (integrable_phiT hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ T₀).norm
      (i₁.norm.add i₂.norm) ?_
    filter_upwards [Lp.coeFn_sub (molV T₀ (expW h₁) h₁) (molV T₀ (expW h₂) h₂)] with x e
    rw [phiT, e, Pi.sub_apply]
    exact norm_sub_le _ _
  rw [integral_add i₁.norm i₂.norm] at hle
  have b₁ := integral_norm_molV_le hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hT₀
  have b₂ := integral_norm_molV_le hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂ hω0₂ hω₂ hT₀
  unfold phiMass
  linarith

include hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂ hω0₂ hω₂ in
/-- **`‖W_{T₀}‖²_{Ḣ⁻¹} ≤ phiHdot`**: explicit, `O(T₀²)`. -/
theorem hdotNegOneSq_phiT_le {T₀ : ℝ} (hT₀ : 1 ≤ T₀) :
    hdotNegOneSq (fun x => phiT T₀ h₁ h₂ x) ≤
      phiHdot B (∫ y, ‖a₁ y‖ ^ 2) (∫ y, ‖a₂ y‖ ^ 2) ω₁ ω₂ T₀ := by
  have hi := integrable_phiT hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ T₀
  have h2 := memLp_phiT hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ T₀
  have hM := integral_norm_phiT_le hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂
    hω0₂ hω₂ hT₀
  set M := phiMass B (∫ y, ‖a₁ y‖ ^ 2) (∫ y, ‖a₂ y‖ ^ 2) ω₁ ω₂ T₀
  have hM0 : 0 ≤ ∫ x, ‖phiT T₀ h₁ h₂ x‖ := integral_nonneg fun _ => norm_nonneg _
  -- the pointwise bound `|W_{T₀}| ≤ 2 vMax`
  have hpt : ∀ᵐ x ∂(volume : Measure R3), ‖phiT T₀ h₁ h₂ x‖ ≤ 2 * vMax B T₀ := by
    filter_upwards [Lp.coeFn_sub (molV T₀ (expW h₁) h₁) (molV T₀ (expW h₂) h₂),
      norm_molV_ae_le hh₁ hB₁ hR₁ hw₁ hT₀, norm_molV_ae_le hh₂ hB₂ hR₂ hw₂ hT₀] with x e v₁ v₂
    rw [phiT, e, Pi.sub_apply]
    exact (norm_sub_le _ _).trans (by linarith)
  have hL2 : ∫⁻ x, ‖phiT T₀ h₁ h₂ x‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * vMax B T₀ * M) := by
    calc ∫⁻ x, ‖phiT T₀ h₁ h₂ x‖ₑ ^ 2
        ≤ ∫⁻ x, ENNReal.ofReal (2 * vMax B T₀) * ‖phiT T₀ h₁ h₂ x‖ₑ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hpt] with x hx
          rw [sq]
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hx
      _ = ENNReal.ofReal (2 * vMax B T₀) * ENNReal.ofReal (∫ x, ‖phiT T₀ h₁ h₂ x‖) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ofReal_integral_norm_eq_lintegral_eNorm hi]
      _ ≤ ENNReal.ofReal (2 * vMax B T₀) * ENNReal.ofReal M := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul (by have := vMax_nonneg B T₀; positivity)]
  refine (hdotNegOneSq_le hi h2).trans ?_
  unfold phiHdot
  gcongr

end Phi

/-! ## Section 3: the quantitative averaging step -/

/-- **PT4f-1, quantitative form.** A per-frame bound `Φ ≤ A + 2 √K √M_A + D` on `τ ∈ [T, 2T]` and
every rotated frame, with `A` jointly measurable and `K` measurable, gives for every AM–GM weight
`λ > 0`: `𝔸_T 𝔼 Φ ≤ 𝔸_T 𝔼 A + (λ 𝔸_T K + D) + λ⁻¹ 𝔸_T 𝔼 M_A`. -/
theorem avgT_dirAvg_le_of_frameBound {Φ : ℝ → HabFrame → R3 → ℝ≥0∞} {T : ℝ} (hT : 0 < T)
    (F : HabFrame) (e3 : R3) (K : ℝ → ℝ) (hKm : Measurable K) (hK0 : ∀ τ, 0 ≤ K τ)
    (A : ℝ → Rot → ℝ≥0∞) (hAm : Measurable (Function.uncurry A)) (MA : ℝ → Rot → ℝ) (D : ℝ)
    {lam : ℝ} (hlam : 0 < lam)
    (hpt : ∀ τ ∈ Icc T (2 * T), ∀ U : Rot,
      Φ τ (F.map (rotU U).symm) ((rotU U).symm e3) ≤
        A τ U + ENNReal.ofReal (2 * (√(K τ) * √(MA τ U))) + ENNReal.ofReal D) :
    avgT T (fun τ => dirAvg (Φ τ) F e3) ≤
      avgT T (fun τ => ∫⁻ U, A τ U ∂rotRho) +
        (ENNReal.ofReal lam * avgT T (fun τ => ENNReal.ofReal (K τ)) + ENNReal.ofReal D) +
        ENNReal.ofReal lam⁻¹ * avgT T (fun τ => ∫⁻ U, ENNReal.ofReal (MA τ U) ∂rotRho) := by
  have hAU : ∀ τ, Measurable (A τ) := fun τ => hAm.comp measurable_prodMk_left
  have hfr : ∀ τ ∈ Icc T (2 * T), dirAvg (Φ τ) F e3 ≤
      (∫⁻ U, A τ U ∂rotRho) + (ENNReal.ofReal lam * ENNReal.ofReal (K τ) + ENNReal.ofReal D) +
        ENNReal.ofReal lam⁻¹ * ∫⁻ U, ENNReal.ofReal (MA τ U) ∂rotRho := by
    intro τ hτ
    rw [← lintegral_majorant_eq (hAU τ) _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun U => (hpt τ hτ U).trans ?_
    have := ofReal_two_sqrt_mul_le (m := MA τ U) (hK0 τ) hlam
    calc A τ U + ENNReal.ofReal (2 * (√(K τ) * √(MA τ U))) + ENNReal.ofReal D
        ≤ A τ U + (ENNReal.ofReal lam * ENNReal.ofReal (K τ) +
          ENNReal.ofReal lam⁻¹ * ENNReal.ofReal (MA τ U)) + ENNReal.ofReal D := by gcongr
      _ = _ := by ring
  have hmeasA : Measurable fun τ => ∫⁻ U, A τ U ∂rotRho := hAm.lintegral_prod_right'
  have hmeasK : Measurable fun τ => ENNReal.ofReal lam * ENNReal.ofReal (K τ) +
      ENNReal.ofReal D :=
    ((ENNReal.measurable_ofReal.comp hKm).const_mul _).add measurable_const
  calc avgT T (fun τ => dirAvg (Φ τ) F e3)
      ≤ avgT T (fun τ => (∫⁻ U, A τ U ∂rotRho) + (ENNReal.ofReal lam * ENNReal.ofReal (K τ) +
          ENNReal.ofReal D) + ENNReal.ofReal lam⁻¹ * ∫⁻ U, ENNReal.ofReal (MA τ U) ∂rotRho) :=
        avgT_mono_Icc hfr
    _ = _ := by
        rw [avgT_add_left (f := fun τ => (∫⁻ U, A τ U ∂rotRho) +
            (ENNReal.ofReal lam * ENNReal.ofReal (K τ) + ENNReal.ofReal D)) (hmeasA.add hmeasK),
          avgT_add_left hmeasA, avgT_const_mul ENNReal.ofReal_ne_top,
          avgT_add_left (f := fun τ => ENNReal.ofReal lam * ENNReal.ofReal (K τ))
            ((ENNReal.measurable_ofReal.comp hKm).const_mul _),
          avgT_const_mul ENNReal.ofReal_ne_top, avgT_const hT]

/-! ## Section 4: the averaged bound, any two media -/

section Avg

variable {h₁ h₂ : R3 → ℝ} {a₁ a₂ : R3 → R3} {B R : ℝ} {ω₁ ω₂ : ℝ → ℝ}

/-- The `T₀`-uniform part of the `M_A` window constant: `2 (2π)³ 6 e^{8B} (A₁ + A₂) + 2 phiHdot`. -/
def cstA (B A₁ A₂ : ℝ) (ω₁ ω₂ : ℝ → ℝ) (T₀ : ℝ) : ℝ≥0∞ :=
  2 * (ENNReal.ofReal ((2 * π) ^ 3) * (ENNReal.ofReal (6 * Real.exp (8 * B)) *
    (ENNReal.ofReal A₁ + ENNReal.ofReal A₂))) + 2 * phiHdot B A₁ A₂ ω₁ ω₂ T₀

theorem lintegral_enorm_sq_eq_vec {a : R3 → R3} (ha : MemLp a 2 volume) :
    ∫⁻ x, ‖a x‖ₑ ^ 2 = ENNReal.ofReal (∫ y, ‖a y‖ ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal (ha.integrable_norm_pow (by norm_num))
    (Eventually.of_forall fun x => by positivity)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

set_option maxHeartbeats 1600000 in
-- the averaged form of `trNormQT_le_frameA_err`: sources, φ = W_{T₀}, rank count, window
/-- **SB6b, `ℝ≥0∞` form.** For two media with `L²` moduli `ω_j` of `∇h_j` (no DtN hypothesis),
`T, T₀, T' ≥ 1`, `ρ₁, ρ₂, λ > 0`, and the data-error input `FrameDataBound … D` for every
`τ ∈ [T, 2T]`, frame and piece data:
`𝔸_T 𝔼 ‖Q_T‖₁ ≤ [sources + V_b] + 2 ‖W_T − W_{T₀}‖₁ + (λ T kRateExplicit + D)
  + λ⁻¹ (3/(4πT)) cstA(T₀)`. -/
theorem avg_trNormQT_le_ennreal
    (hh₁ : MemLp h₁ 2 volume) (hB₁ : ∀ x, |h₁ x| ≤ B) (hR₁ : ∀ y, R < ‖y‖ → h₁ y = 0)
    (hw₁ : HasWeakGrad h₁ a₁) (ha₁ : MemLp a₁ 2 volume)
    (hωm₁ : Monotone ω₁) (hω0₁ : ∀ t, 0 ≤ ω₁ t)
    (hω₁ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a₁ (x - z) - a₁ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₁ ‖z‖ ^ 2))
    (hh₂ : MemLp h₂ 2 volume) (hB₂ : ∀ x, |h₂ x| ≤ B) (hR₂ : ∀ y, R < ‖y‖ → h₂ y = 0)
    (hw₂ : HasWeakGrad h₂ a₂) (ha₂ : MemLp a₂ 2 volume)
    (hωm₂ : Monotone ω₂) (hω0₂ : ∀ t, 0 ≤ ω₂ t)
    (hω₂ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a₂ (x - z) - a₂ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₂ ‖z‖ ^ 2))
    (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0)
    {η₀ : R3 → ℝ} (hη0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η₀) (hη0c : HasCompactSupport η₀)
    (h01 : ∀ x, |η₀ x| ≤ 1) (hone : ∀ x, ‖x‖ ≤ R + 1 → η₀ x = 1)
    (hη : Continuous (fun x => (η₀ x : ℂ))) (hηc : HasCompactSupport (fun x => (η₀ x : ℂ)))
    {T T₀ T' ρ₁ ρ₂ lam D : ℝ} (hT : 1 ≤ T) (hT₀ : 1 ≤ T₀) (hT' : 1 ≤ T')
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hlam : 0 < lam)
    (hD : ∀ (τ : ℝ) (hτ : τ ∈ Icc T (2 * T)) (F' : HabFrame) (e3' : R3) (he3' : ‖e3'‖ = 1)
      (P : PieceData τ F'), FrameDataBound hh₁ hB₁ hh₂ hB₂ hT hτ P he3' D) :
    avgT T (fun τ => dirAvg (trNormQT hη hηc h₁ h₂ T τ) F e3) ≤
      ENNReal.ofReal (2 * molC B) * (ENNReal.ofReal ((2 * π) ^ 3)⁻¹ * srcBnd T h₁ +
          ENNReal.ofReal ((2 * π) ^ 3)⁻¹ * srcBnd T h₁ +
          (ENNReal.ofReal ((2 * π) ^ 3)⁻¹ * srcBnd T h₂ +
            ENNReal.ofReal ((2 * π) ^ 3)⁻¹ * srcBnd T h₂) +
          ENNReal.ofReal (2 * ∫ x, molVb T h₁ hh₁ B x) +
          ENNReal.ofReal (2 * ∫ x, molVb T h₂ hh₂ B x)) +
        2 * ENNReal.ofReal (∫ x, ‖vB T h₁ h₂ (phiT T₀ h₁ h₂) x‖) +
        (ENNReal.ofReal lam * ENNReal.ofReal (T * kRateExplicit B (∫ y, ‖a₁ y‖ ^ 2)
            (∫ y, ‖a₂ y‖ ^ 2) ω₁ ω₂ T T' ρ₁ ρ₂) + ENNReal.ofReal D) +
        ENNReal.ofReal lam⁻¹ * (ENNReal.ofReal (3 / (4 * π * T)) *
          cstA B (∫ y, ‖a₁ y‖ ^ 2) (∫ y, ‖a₂ y‖ ^ 2) ω₁ ω₂ T₀) := by
  have hT0 : 0 < T := by linarith
  have hη1C : ∀ x, ‖x‖ ≤ R + 1 → conj ((η₀ x : ℂ)) * (η₀ x : ℂ) = 1 := fun x hx => by
    simp [hone x hx]
  set φ := phiT T₀ h₁ h₂
  have hφ : Integrable (fun x => φ x) := integrable_phiT hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ T₀
  have hηφ := hηr_phiT hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ T₀ hη1C
  set c := ENNReal.ofReal (2 * molC B)
  set c' := ENNReal.ofReal ((2 * π) ^ 3)⁻¹
  have ms₁p : Measurable (Function.uncurry fun τ U => srcHS (srcWeight η₀ (fun x => (η₀ x : ℂ))
      (molR T (expW h₁) h₁) (molVg T h₁) (molG T (expW h₁) h₁) τ) τ (F.map (rotU U).symm) ((rotU
      U).symm e3)) :=
    measurable_srcHS_srcWeight_rot _ _ _ hη0.continuous hη hηc F e3
  have ms₁m : Measurable (Function.uncurry fun τ U => srcHS (srcWeight η₀ (fun x => conj (η₀ x :
      ℂ)) (molR T (expW h₁) h₁) (molVg T h₁) (molG T (expW h₁) h₁) τ) τ (F.map (rotU U).symm).neg
      ((rotU U).symm e3)) :=
    measurable_srcHS_srcWeight_rot_neg _ _ _ hη0.continuous hη hηc F e3
  have ms₂p : Measurable (Function.uncurry fun τ U => srcHS (srcWeight η₀ (fun x => (η₀ x : ℂ))
      (molR T (expW h₂) h₂) (molVg T h₂) (molG T (expW h₂) h₂) τ) τ (F.map (rotU U).symm) ((rotU
      U).symm e3)) :=
    measurable_srcHS_srcWeight_rot _ _ _ hη0.continuous hη hηc F e3
  have ms₂m : Measurable (Function.uncurry fun τ U => srcHS (srcWeight η₀ (fun x => conj (η₀ x :
      ℂ)) (molR T (expW h₂) h₂) (molVg T h₂) (molG T (expW h₂) h₂) τ) τ (F.map (rotU U).symm).neg
      ((rotU U).symm e3)) :=
    measurable_srcHS_srcWeight_rot_neg _ _ _ hη0.continuous hη hηc F e3
  have hconj : Continuous (fun x => conj (η₀ x : ℂ)) := Complex.continuous_conj.comp hη
  have hconjc : HasCompactSupport (fun x => conj (η₀ x : ℂ)) :=
    hηc.comp_left (g := conj) (map_zero _)
  have hn1 : ∀ x, ‖(η₀ x : ℂ)‖ ≤ 1 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact h01 x
  have hn1' : ∀ x, ‖conj (η₀ x : ℂ)‖ ≤ 1 := fun x => by rw [RCLike.norm_conj]; exact hn1 x
  have hcut : ∀ x, ‖x‖ ≤ R + 1 → (η₀ x : ℂ) * (η₀ x : ℂ) = 1 := fun x hx => by simp [hone x hx]
  have hcut' : ∀ x, ‖x‖ ≤ R + 1 → (η₀ x : ℂ) * conj (η₀ x : ℂ) = 1 := fun x hx => by
    simp [hone x hx]
  have hn13 : inner ℝ F.neg.e1 e3 = 0 := by simp [HabFrame.neg, inner_neg_left, h13]
  have hn23 : inner ℝ F.neg.e2 e3 = 0 := by simp [HabFrame.neg, inner_neg_left, h23]
  have avgP : ∀ {h : R3 → ℝ}, MemLp h 2 volume → (∀ x, |h x| ≤ B) → (∀ y, R < ‖y‖ → h y = 0) →
      avgT T (fun τ => ∫⁻ U, srcHS (srcWeight η₀ (fun x => (η₀ x : ℂ)) (molR T (expW h) h) (molVg
          T h) (molG T (expW h) h) τ) τ (F.map (rotU U).symm) ((rotU U).symm e3) ∂rotRho) ≤ srcBnd
          T h := fun hh hB hR =>
    avg_srcHS_le_srcBnd hη0.continuous hη hηc h01 hn1 hcut hh hB hR hT0 F he3 h13 h23
  have avgM : ∀ {h : R3 → ℝ}, MemLp h 2 volume → (∀ x, |h x| ≤ B) → (∀ y, R < ‖y‖ → h y = 0) →
      avgT T (fun τ => ∫⁻ U, srcHS (srcWeight η₀ (fun x => conj (η₀ x : ℂ)) (molR T (expW h) h)
          (molVg T h) (molG T (expW h) h) τ) τ (F.map (rotU U).symm).neg ((rotU U).symm e3)
          ∂rotRho) ≤ srcBnd T h := fun hh hB hR => by
    simp_rw [frame_map_neg]
    exact avg_srcHS_le_srcBnd hη0.continuous hconj hconjc h01 hn1' hcut' hh hB hR hT0 F.neg he3
      hn13 hn23
  set A : ℝ → Rot → ℝ≥0∞ := fun τ U =>
    frameA η₀ B T τ (F.map (rotU U).symm) ((rotU U).symm e3) h₁ h₂ hh₁ hh₂ φ with hAdef
  set MA : ℝ → Rot → ℝ := fun τ U => (hsKer (kerF (gTil T h₁ a₁ h₂ a₂) (fun x => φ x)) τ
      (F.map (rotU U).symm) ((rotU U).symm e3)).toReal with hMAdef
  have hAm : Measurable (Function.uncurry A) := by
    simp only [hAdef]
    unfold frameA srcA
    exact ((((((ms₁p.const_mul _).add (ms₁m.const_mul _)).add ((ms₂p.const_mul _).add
      (ms₂m.const_mul _))).add measurable_const).add measurable_const).const_mul _).add
      measurable_const
  have key := avgT_dirAvg_le_of_frameBound (Φ := trNormQT hη hηc h₁ h₂ T) hT0 F e3
    (Kmol B h₁ h₂ hh₁ hh₂ T) (measurable_Kmol hh₁ hh₂ T) (Kmol_nonneg hh₁ hh₂ T) A hAm MA D hlam
    (fun τ hτ U => by
      obtain ⟨P, hPη, hR6⟩ := exists_pieceData (by linarith [hτ.1] : 1 ≤ τ) (F.map (rotU U).symm)
        hη0 hη0c
      exact trNormQT_le_frameA_err hh₁ hB₁ hR₁ hw₁ ha₁ hh₂ hB₂ hR₂ hw₂ ha₂ hT hτ _
        (norm_rot_e3 he3 U) (inner_rot_e1 h13 U) (inner_rot_e2 h23 U) P hPη hR6 h01 hone φ hφ
        hηφ hη hηc (hD τ hτ _ _ (norm_rot_e3 he3 U) P))
  refine key.trans ?_
  -- the three averages
  have hAavg : avgT T (fun τ => ∫⁻ U, A τ U ∂rotRho) ≤ c * (c' * srcBnd T h₁ + c' * srcBnd T h₁ +
      (c' * srcBnd T h₂ + c' * srcBnd T h₂) + ENNReal.ofReal (2 * ∫ x, molVb T h₁ hh₁ B x) +
      ENNReal.ofReal (2 * ∫ x, molVb T h₂ hh₂ B x)) +
      2 * ENNReal.ofReal (∫ x, ‖vB T h₁ h₂ φ x‖) := by
    have e := avgT_dir_eq hT0 ms₁p ms₁m ms₂p ms₂m (c := c) (c' := c') ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top (ENNReal.ofReal (2 * ∫ x, molVb T h₁ hh₁ B x))
      (ENNReal.ofReal (2 * ∫ x, molVb T h₂ hh₂ B x)) (2 * ENNReal.ofReal (∫ x, ‖vB T h₁ h₂ φ x‖))
    refine (le_of_eq e).trans ?_
    gcongr
    · exact avgP hh₁ hB₁ hR₁
    · exact avgM hh₁ hB₁ hR₁
    · exact avgP hh₂ hB₂ hR₂
    · exact avgM hh₂ hB₂ hR₂
  have hKavg : avgT T (fun τ => ENNReal.ofReal (Kmol B h₁ h₂ hh₁ hh₂ T τ)) ≤
      ENNReal.ofReal (T * kRateExplicit B (∫ y, ‖a₁ y‖ ^ 2) (∫ y, ‖a₂ y‖ ^ 2) ω₁ ω₂ T T' ρ₁ ρ₂) := by
    refine (avgT_mono_Icc (g := fun _ => ENNReal.ofReal (T * kRateExplicit B (∫ y, ‖a₁ y‖ ^ 2)
      (∫ y, ‖a₂ y‖ ^ 2) ω₁ ω₂ T T' ρ₁ ρ₂)) fun τ hτ => ENNReal.ofReal_le_ofReal
        (Kmol_le_explicit hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂ hω0₂ hω₂
          hT hT' hτ hρ₁ hρ₂)).trans (le_of_eq ?_)
    exact avgT_const hT0 _
  have hMavg : avgT T (fun τ => ∫⁻ U, ENNReal.ofReal (MA τ U) ∂rotRho) ≤
      ENNReal.ofReal (3 / (4 * π * T)) *
        cstA B (∫ y, ‖a₁ y‖ ^ 2) (∫ y, ‖a₂ y‖ ^ 2) ω₁ ω₂ T₀ := by
    have e : ∀ τ, ∫⁻ U, ENNReal.ofReal (MA τ U) ∂rotRho =
        dirAvg (fun F' e' => hsKer (kerF (gTil T h₁ a₁ h₂ a₂) (fun x => φ x)) τ F' e') F e3 :=
      fun τ => by
        unfold dirAvg
        refine lintegral_congr fun U => ENNReal.ofReal_toReal ?_
        exact (besselBound_QA (τ := τ) hη hηc hh₁ hB₁ hR₁ hw₁ ha₁ hh₂ hB₂ hR₂ hw₂ ha₂ _
          (norm_rot_e3 he3 U) (inner_rot_e1 h13 U) (inner_rot_e2 h23 U) hη1C hφ hηφ T).2.ne
    simp_rw [e]
    refine (window_QA_uniform hh₁ hB₁ hR₁ hw₁ ha₁ hh₂ hB₂ hR₂ hw₂ ha₂ hφ hT0 F he3 h23).trans ?_
    rw [lintegral_enorm_sq_eq_vec ha₁, lintegral_enorm_sq_eq_vec ha₂]
    unfold cstA
    gcongr
    exact hdotNegOneSq_phiT_le hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂
        hω0₂ hω₂ hT₀
  gcongr


end Avg

/-! ## Section 5: the explicit real rate -/

/-- The explicit source majorant (`srcBnd` with `Γ` and `T²‖r‖²` replaced by their bounds). -/
def srcOmega (B A : ℝ) (ω : ℝ → ℝ) (T ρ₁ ρ₂ : ℝ) : ℝ :=
  248832 / π * (2 * gamOmega B A ω T ρ₁ ρ₂ +
    288 * (2 * π) ^ 3 * (81 * (2 * Real.exp (4 * B)) ^ 2 * ω T⁻¹ ^ 2))

/-- The explicit `L¹` defect `dV(S)` of the two potentials. -/
def dVOmega (B A₁ A₂ : ℝ) (ω₁ ω₂ : ℝ → ℝ) (S : ℝ) : ℝ :=
  3 * (18 * B * molKap * Real.exp (4 * B) + 2) * (√A₁ * ω₁ S⁻¹ + √A₂ * ω₂ S⁻¹)

/-- `cstA` as a real number. -/
def cstR (B A₁ A₂ : ℝ) (ω₁ ω₂ : ℝ → ℝ) (T₀ : ℝ) : ℝ :=
  2 * ((2 * π) ^ 3 * (6 * Real.exp (8 * B) * (A₁ + A₂))) +
    2 * (phiMass B A₁ A₂ ω₁ ω₂ T₀ ^ 2 * ballJ2.toReal +
      (2 * π) ^ 3 * (2 * vMax B T₀ * phiMass B A₁ A₂ ω₁ ω₂ T₀))

/-- **The explicit SB6b rate** (`A_j = ‖a_j‖₂²`; free parameters `T₀, T', ρ₁, ρ₂, λ`). -/
def stabRate (B A₁ A₂ : ℝ) (ω₁ ω₂ : ℝ → ℝ) (T T₀ T' ρ₁ ρ₂ lam : ℝ) : ℝ :=
  2 * molC B * (((2 * π) ^ 3)⁻¹ * srcOmega B A₁ ω₁ T ρ₁ ρ₂ +
      ((2 * π) ^ 3)⁻¹ * srcOmega B A₁ ω₁ T ρ₁ ρ₂ +
      (((2 * π) ^ 3)⁻¹ * srcOmega B A₂ ω₂ T ρ₁ ρ₂ + ((2 * π) ^ 3)⁻¹ * srcOmega B A₂ ω₂ T ρ₁ ρ₂) +
      2 * vbOmega B A₁ ω₁ T T' + 2 * vbOmega B A₂ ω₂ T T') +
    2 * (dVOmega B A₁ A₂ ω₁ ω₂ T + dVOmega B A₁ A₂ ω₁ ω₂ T₀) +
    lam * (T * kRateExplicit B A₁ A₂ ω₁ ω₂ T T' ρ₁ ρ₂) +
    lam⁻¹ * (3 / (4 * π * T) * cstR B A₁ A₂ ω₁ ω₂ T₀)

/-- Bookkeeping: the `ℝ≥0∞` shape of `avg_trNormQT_le_ennreal` with real entries. -/
theorem shape_eq (a e s₁ s₂ v₁ v₂ d l k l' m c : ℝ≥0) (D : ℝ) :
    ENNReal.ofReal a * (ENNReal.ofReal e * ENNReal.ofReal s₁ + ENNReal.ofReal e * ENNReal.ofReal s₁ +
        (ENNReal.ofReal e * ENNReal.ofReal s₂ + ENNReal.ofReal e * ENNReal.ofReal s₂) +
        ENNReal.ofReal (2 * v₁) + ENNReal.ofReal (2 * v₂)) + 2 * ENNReal.ofReal d +
      (ENNReal.ofReal l * ENNReal.ofReal k + ENNReal.ofReal D) +
      ENNReal.ofReal l' * (ENNReal.ofReal m * ENNReal.ofReal c) =
    ENNReal.ofReal ((a : ℝ) * (e * s₁ + e * s₁ + (e * s₂ + e * s₂) + 2 * v₁ + 2 * v₂) + 2 * d +
      l * k + l' * (m * c)) + ENNReal.ofReal D := by
  rw [show ((a : ℝ) * (e * s₁ + e * s₁ + (e * s₂ + e * s₂) + 2 * v₁ + 2 * v₂) + 2 * d +
      l * k + l' * (m * c)) = ((a * (e * s₁ + e * s₁ + (e * s₂ + e * s₂) + 2 * v₁ + 2 * v₂) +
        2 * d + l * k + l' * (m * c) : ℝ≥0) : ℝ) by push_cast; ring,
    show (2 * (v₁ : ℝ)) = ((2 * v₁ : ℝ≥0) : ℝ) by push_cast; ring,
    show (2 * (v₂ : ℝ)) = ((2 * v₂ : ℝ≥0) : ℝ) by push_cast; ring]
  simp only [ENNReal.ofReal_coe_nnreal]
  push_cast
  ring

section Rate

variable {h h₁ h₂ : R3 → ℝ} {a a₁ a₂ : R3 → R3} {B R : ℝ} {ω ω₁ ω₂ : ℝ → ℝ}

theorem srcOmega_nonneg (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume)
    (hωm : Monotone ω) (hω0 : ∀ t, 0 ≤ ω t)
    (hω : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a (x - z) - a x‖ ^ 2) ≤
      ENNReal.ofReal (ω ‖z‖ ^ 2))
    {T ρ₁ ρ₂ : ℝ} (hT : 1 ≤ T) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    0 ≤ srcOmega B (∫ y, ‖a y‖ ^ 2) ω T ρ₁ ρ₂ := by
  have := (gamOmega_nonneg hh hB hR hw ha hωm hω0 hω hT hρ₁ hρ₂).2.2
  unfold srcOmega
  positivity

/-- **`srcBnd ≤ srcOmega`**. -/
theorem srcBnd_le (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume)
    (hωm : Monotone ω) (hω0 : ∀ t, 0 ≤ ω t)
    (hω : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a (x - z) - a x‖ ^ 2) ≤
      ENNReal.ofReal (ω ‖z‖ ^ 2))
    {T ρ₁ ρ₂ : ℝ} (hT : 1 ≤ T) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    srcBnd T h ≤ ENNReal.ofReal (srcOmega B (∫ y, ‖a y‖ ^ 2) ω T ρ₁ ρ₂) := by
  have hT0 : 0 < T := by linarith
  have hg := gammaW_qSrc_le_gamOmega hh hB hR hw ha hωm hω0 hω hT hρ₁ hρ₂
  have hg0 := (gamOmega_nonneg hh hB hR hw ha hωm hω0 hω hT hρ₁ hρ₂).2.2
  have hr := sq_mul_integral_norm_sq_molR_le_omega hh hB hR hw ha hωm hω0 hω hT
  have hX : 0 ≤ ∫ x, ‖molR T (expW h) h x‖ ^ 2 := integral_nonneg fun _ => by positivity
  unfold srcBnd srcOmega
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

theorem dV_le_dVOmega (hh₁ : MemLp h₁ 2 volume) (hB₁ : ∀ x, |h₁ x| ≤ B)
    (hR₁ : ∀ y, R < ‖y‖ → h₁ y = 0) (hw₁ : HasWeakGrad h₁ a₁) (ha₁ : MemLp a₁ 2 volume)
    (hωm₁ : Monotone ω₁) (hω0₁ : ∀ t, 0 ≤ ω₁ t)
    (hω₁ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a₁ (x - z) - a₁ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₁ ‖z‖ ^ 2))
    (hh₂ : MemLp h₂ 2 volume) (hB₂ : ∀ x, |h₂ x| ≤ B)
    (hR₂ : ∀ y, R < ‖y‖ → h₂ y = 0) (hw₂ : HasWeakGrad h₂ a₂) (ha₂ : MemLp a₂ 2 volume)
    (hωm₂ : Monotone ω₂) (hω0₂ : ∀ t, 0 ≤ ω₂ t)
    (hω₂ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a₂ (x - z) - a₂ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₂ ‖z‖ ^ 2)) {S : ℝ} (hS : 1 ≤ S) :
    dV S h₁ h₂ a₁ a₂ ≤ dVOmega B (∫ y, ‖a₁ y‖ ^ 2) (∫ y, ‖a₂ y‖ ^ 2) ω₁ ω₂ S := by
  have e₁ := integral_norm_molV_sub_le_omega hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hS
  have e₂ := integral_norm_molV_sub_le_omega hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂ hω0₂ hω₂ hS
  unfold dV dVOmega
  linarith

theorem vgMass_nonneg (B A : ℝ) (ω : ℝ → ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hω0 : ∀ t, 0 ≤ ω t)
    (T : ℝ) : 0 ≤ vgMass B A ω T := by
  have := hω0 T⁻¹
  have := molKap_nonneg
  unfold vgMass; positivity

theorem cstA_le {B A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hB : 0 ≤ B)
    (hω0₁ : ∀ t, 0 ≤ ω₁ t) (hω0₂ : ∀ t, 0 ≤ ω₂ t) (T₀ : ℝ) :
    cstA B A₁ A₂ ω₁ ω₂ T₀ ≤ ENNReal.ofReal (cstR B A₁ A₂ ω₁ ω₂ T₀) := by
  have hp : 0 ≤ phiMass B A₁ A₂ ω₁ ω₂ T₀ :=
    add_nonneg (vgMass_nonneg B A₁ ω₁ hA₁ hB hω0₁ T₀) (vgMass_nonneg B A₂ ω₂ hA₂ hB hω0₂ T₀)
  have hv := vMax_nonneg B T₀
  have hJ : ballJ2 = ENNReal.ofReal ballJ2.toReal := (ENNReal.ofReal_toReal ballJ2_lt_top.ne).symm
  unfold cstA phiHdot cstR
  rw [hJ, ← ENNReal.ofReal_add hA₁ hA₂, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg]

set_option maxHeartbeats 1600000 in
-- assembling the explicit rate from the `ℝ≥0∞` bound
/-- **SB6b headline: the averaged trace bound with an explicit rate, any two media.**
For two media `γ_j = e^{2h_j}` with `|h_j| ≤ B`, `h_j = 0` off `B_R`, `∇h_j = a_j ∈ L²` with `L²`
moduli `ω_j` (monotone, `≥ 0`), a smooth cut-off `η₀` (`|η₀| ≤ 1`, `= 1` on `B_{R+1}`), any frame
with unit `e₃ ⊥ F.e₁, F.e₂`, `T, T₀, T' ≥ 1`, `ρ₁, ρ₂, λ > 0`, and the data-error input
`FrameDataBound … D` (the only named input):
`𝔸_T 𝔼 ‖Q_T‖₁ ≤ stabRate(B, ‖a₁‖₂², ‖a₂‖₂², ω₁, ω₂, T, T₀, T', ρ₁, ρ₂, λ) + D`.
No DtN equality is assumed, and `stabRate` depends on the media only through
`B, ‖a_j‖₂², ω_j` (and `R` through nothing but the cut-off). -/
theorem avg_trNormQT_le
    (hh₁ : MemLp h₁ 2 volume) (hB₁ : ∀ x, |h₁ x| ≤ B) (hR₁ : ∀ y, R < ‖y‖ → h₁ y = 0)
    (hw₁ : HasWeakGrad h₁ a₁) (ha₁ : MemLp a₁ 2 volume)
    (hωm₁ : Monotone ω₁) (hω0₁ : ∀ t, 0 ≤ ω₁ t)
    (hω₁ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a₁ (x - z) - a₁ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₁ ‖z‖ ^ 2))
    (hh₂ : MemLp h₂ 2 volume) (hB₂ : ∀ x, |h₂ x| ≤ B) (hR₂ : ∀ y, R < ‖y‖ → h₂ y = 0)
    (hw₂ : HasWeakGrad h₂ a₂) (ha₂ : MemLp a₂ 2 volume)
    (hωm₂ : Monotone ω₂) (hω0₂ : ∀ t, 0 ≤ ω₂ t)
    (hω₂ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a₂ (x - z) - a₂ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₂ ‖z‖ ^ 2))
    (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0)
    {η₀ : R3 → ℝ} (hη0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η₀) (hη0c : HasCompactSupport η₀)
    (h01 : ∀ x, |η₀ x| ≤ 1) (hone : ∀ x, ‖x‖ ≤ R + 1 → η₀ x = 1)
    (hη : Continuous (fun x => (η₀ x : ℂ))) (hηc : HasCompactSupport (fun x => (η₀ x : ℂ)))
    {T T₀ T' ρ₁ ρ₂ lam D : ℝ} (hT : 1 ≤ T) (hT₀ : 1 ≤ T₀) (hT' : 1 ≤ T')
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hlam : 0 < lam)
    (hD : ∀ (τ : ℝ) (hτ : τ ∈ Icc T (2 * T)) (F' : HabFrame) (e3' : R3) (he3' : ‖e3'‖ = 1)
      (P : PieceData τ F'), FrameDataBound hh₁ hB₁ hh₂ hB₂ hT hτ P he3' D) :
    avgT T (fun τ => dirAvg (trNormQT hη hηc h₁ h₂ T τ) F e3) ≤
      ENNReal.ofReal (stabRate B (∫ y, ‖a₁ y‖ ^ 2) (∫ y, ‖a₂ y‖ ^ 2) ω₁ ω₂ T T₀ T' ρ₁ ρ₂ lam) +
        ENNReal.ofReal D := by
  have hT0 : 0 < T := by linarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB₁ 0)
  set A₁ := ∫ y, ‖a₁ y‖ ^ 2
  set A₂ := ∫ y, ‖a₂ y‖ ^ 2
  have hA₁ : 0 ≤ A₁ := integral_nonneg fun _ => sq_nonneg _
  have hA₂ : 0 ≤ A₂ := integral_nonneg fun _ => sq_nonneg _
  refine (avg_trNormQT_le_ennreal hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂ hω0₂
    hω₂ F he3 h13 h23 hη0 hη0c h01 hone hη hηc hT hT₀ hT' hρ₁ hρ₂ hlam hD).trans ?_
  have s₁ := srcBnd_le hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hT hρ₁ hρ₂
  have s₂ := srcBnd_le hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂ hω0₂ hω₂ hT hρ₁ hρ₂
  have v₁ := integral_molVb_le_omega hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hT hT'
  have v₂ := integral_molVb_le_omega hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂ hω0₂ hω₂ hT hT'
  have dB := integral_norm_vB_le hh₁ hB₁ hR₁ ha₁ hh₂ hB₂ hR₂ ha₂ T T₀
  have d₁ := dV_le_dVOmega hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂ hω0₂ hω₂ hT
  have d₂ := dV_le_dVOmega hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂ hω0₂ hω₂ hT₀
  have cA := cstA_le (ω₁ := ω₁) (ω₂ := ω₂) hA₁ hA₂ hB0 hω0₁ hω0₂ T₀
  -- nonnegativity of every real entry
  have n₀ : 0 ≤ 2 * molC B := by linarith [W12TraceDecayAssembly3D.one_le_molC B]
  have n₁ := srcOmega_nonneg hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hT hρ₁ hρ₂
  have n₂ := srcOmega_nonneg hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂ hω0₂ hω₂ hT hρ₁ hρ₂
  have nv₁ : 0 ≤ vbOmega B A₁ ω₁ T T' := (integral_nonneg fun x => molVb_nonneg T hh₁ B x).trans v₁
  have nv₂ : 0 ≤ vbOmega B A₂ ω₂ T T' := (integral_nonneg fun x => molVb_nonneg T hh₂ B x).trans v₂
  have nd : 0 ≤ dVOmega B A₁ A₂ ω₁ ω₂ T + dVOmega B A₁ A₂ ω₁ ω₂ T₀ := by
    have := hω0₁ T⁻¹; have := hω0₂ T⁻¹; have := hω0₁ T₀⁻¹; have := hω0₂ T₀⁻¹
    have := molKap_nonneg
    unfold dVOmega; positivity
  have nk : 0 ≤ T * kRateExplicit B A₁ A₂ ω₁ ω₂ T T' ρ₁ ρ₂ :=
    mul_nonneg hT0.le (le_max_left _ _)
  have nc : 0 ≤ cstR B A₁ A₂ ω₁ ω₂ T₀ := by
    have hp : 0 ≤ phiMass B A₁ A₂ ω₁ ω₂ T₀ :=
      add_nonneg (vgMass_nonneg B A₁ ω₁ hA₁ hB0 hω0₁ T₀) (vgMass_nonneg B A₂ ω₂ hA₂ hB0 hω0₂ T₀)
    have := vMax_nonneg B T₀
    unfold cstR; positivity
  calc _ ≤ ENNReal.ofReal (2 * molC B) *
        (ENNReal.ofReal ((2 * π) ^ 3)⁻¹ * ENNReal.ofReal (srcOmega B A₁ ω₁ T ρ₁ ρ₂) +
          ENNReal.ofReal ((2 * π) ^ 3)⁻¹ * ENNReal.ofReal (srcOmega B A₁ ω₁ T ρ₁ ρ₂) +
          (ENNReal.ofReal ((2 * π) ^ 3)⁻¹ * ENNReal.ofReal (srcOmega B A₂ ω₂ T ρ₁ ρ₂) +
            ENNReal.ofReal ((2 * π) ^ 3)⁻¹ * ENNReal.ofReal (srcOmega B A₂ ω₂ T ρ₁ ρ₂)) +
          ENNReal.ofReal (2 * vbOmega B A₁ ω₁ T T') + ENNReal.ofReal (2 * vbOmega B A₂ ω₂ T T')) +
        2 * ENNReal.ofReal (dVOmega B A₁ A₂ ω₁ ω₂ T + dVOmega B A₁ A₂ ω₁ ω₂ T₀) +
        (ENNReal.ofReal lam * ENNReal.ofReal (T * kRateExplicit B A₁ A₂ ω₁ ω₂ T T' ρ₁ ρ₂) +
          ENNReal.ofReal D) +
        ENNReal.ofReal lam⁻¹ * (ENNReal.ofReal (3 / (4 * π * T)) *
          ENNReal.ofReal (cstR B A₁ A₂ ω₁ ω₂ T₀)) := by
        gcongr
        first | exact s₁ | exact s₂ | exact cA |
          exact ENNReal.ofReal_le_ofReal (by linarith) | linarith
    _ = _ := shape_eq ⟨_, n₀⟩ ⟨((2 * π) ^ 3)⁻¹, by positivity⟩ ⟨_, n₁⟩ ⟨_, n₂⟩ ⟨_, nv₁⟩ ⟨_, nv₂⟩
          ⟨_, nd⟩ ⟨lam, hlam.le⟩ ⟨_, nk⟩ ⟨lam⁻¹, inv_nonneg.2 hlam.le⟩
          ⟨3 / (4 * π * T), by positivity⟩ ⟨_, nc⟩ D

end Rate


/-! ## Section 6: the data error varying with `τ` and the frame (SB6c interface) -/

section Rot

variable {h₁ h₂ : R3 → ℝ} {a₁ a₂ : R3 → R3} {B R : ℝ} {ω₁ ω₂ : ℝ → ℝ}

/-- `avgT_dirAvg_le_of_frameBound` with a data error `Dd τ U` that varies with `τ` and the
rotation (jointly measurable) and is kept inside the averages. -/
theorem avgT_dirAvg_le_of_frameBound_rot {Φ : ℝ → HabFrame → R3 → ℝ≥0∞} {T : ℝ} (hT : 0 < T)
    (F : HabFrame) (e3 : R3) (K : ℝ → ℝ) (hKm : Measurable K) (hK0 : ∀ τ, 0 ≤ K τ)
    (A : ℝ → Rot → ℝ≥0∞) (hAm : Measurable (Function.uncurry A)) (MA : ℝ → Rot → ℝ)
    (Dd : ℝ → Rot → ℝ≥0∞) (hDm : Measurable (Function.uncurry Dd))
    {lam : ℝ} (hlam : 0 < lam)
    (hpt : ∀ τ ∈ Icc T (2 * T), ∀ U : Rot,
      Φ τ (F.map (rotU U).symm) ((rotU U).symm e3) ≤
        A τ U + ENNReal.ofReal (2 * (√(K τ) * √(MA τ U))) + Dd τ U) :
    avgT T (fun τ => dirAvg (Φ τ) F e3) ≤
      avgT T (fun τ => ∫⁻ U, Dd τ U ∂rotRho) +
        (avgT T (fun τ => ∫⁻ U, A τ U ∂rotRho) +
          ENNReal.ofReal lam * avgT T (fun τ => ENNReal.ofReal (K τ)) +
          ENNReal.ofReal lam⁻¹ * avgT T (fun τ => ∫⁻ U, ENNReal.ofReal (MA τ U) ∂rotRho)) := by
  have hAU : ∀ τ, Measurable (A τ) := fun τ => hAm.comp measurable_prodMk_left
  have hDU : ∀ τ, Measurable (Dd τ) := fun τ => hDm.comp measurable_prodMk_left
  have hfr : ∀ τ ∈ Icc T (2 * T), dirAvg (Φ τ) F e3 ≤
      (∫⁻ U, Dd τ U ∂rotRho) + ((∫⁻ U, A τ U ∂rotRho) +
        ENNReal.ofReal lam * ENNReal.ofReal (K τ) +
        ENNReal.ofReal lam⁻¹ * ∫⁻ U, ENNReal.ofReal (MA τ U) ∂rotRho) := by
    intro τ hτ
    rw [← lintegral_majorant_eq (hAU τ) _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left (hDU τ)]
    refine lintegral_mono fun U => (hpt τ hτ U).trans ?_
    have := ofReal_two_sqrt_mul_le (m := MA τ U) (hK0 τ) hlam
    calc A τ U + ENNReal.ofReal (2 * (√(K τ) * √(MA τ U))) + Dd τ U
        ≤ A τ U + (ENNReal.ofReal lam * ENNReal.ofReal (K τ) +
          ENNReal.ofReal lam⁻¹ * ENNReal.ofReal (MA τ U)) + Dd τ U := by gcongr
      _ = _ := by ring
  have hmeasD : Measurable fun τ => ∫⁻ U, Dd τ U ∂rotRho := hDm.lintegral_prod_right'
  have hmeasA : Measurable fun τ => ∫⁻ U, A τ U ∂rotRho := hAm.lintegral_prod_right'
  have hmeasK : Measurable fun τ => ENNReal.ofReal lam * ENNReal.ofReal (K τ) :=
    (ENNReal.measurable_ofReal.comp hKm).const_mul _
  calc avgT T (fun τ => dirAvg (Φ τ) F e3)
      ≤ avgT T (fun τ => (∫⁻ U, Dd τ U ∂rotRho) + ((∫⁻ U, A τ U ∂rotRho) +
          ENNReal.ofReal lam * ENNReal.ofReal (K τ) +
          ENNReal.ofReal lam⁻¹ * ∫⁻ U, ENNReal.ofReal (MA τ U) ∂rotRho)) :=
        avgT_mono_Icc hfr
    _ = _ := by
        rw [avgT_add_left hmeasD,
          avgT_add_left (f := fun τ => (∫⁻ U, A τ U ∂rotRho) +
            ENNReal.ofReal lam * ENNReal.ofReal (K τ)) (hmeasA.add hmeasK),
          avgT_add_left hmeasA, avgT_const_mul ENNReal.ofReal_ne_top,
          avgT_const_mul ENNReal.ofReal_ne_top]

set_option maxHeartbeats 1600000 in
-- `avg_trNormQT_le_ennreal` with the data error inside the averages
/-- **SB6b, `ℝ≥0∞` form, frame-dependent data error.** As `avg_trNormQT_le_ennreal`, but the input
`FrameDataBound … (Dd τ U).toReal` is asked only for the piece data the proof uses
(`P.η = η₀`, `HabRealise6`) and only where `Dd τ U ≠ ⊤`, and its size `Dd τ U` may vary with `τ` and the rotation `U`
(jointly measurable); it enters as `𝔸_T 𝔼_U Dd`. -/
theorem avg_trNormQT_le_ennreal_rot
    (hh₁ : MemLp h₁ 2 volume) (hB₁ : ∀ x, |h₁ x| ≤ B) (hR₁ : ∀ y, R < ‖y‖ → h₁ y = 0)
    (hw₁ : HasWeakGrad h₁ a₁) (ha₁ : MemLp a₁ 2 volume)
    (hωm₁ : Monotone ω₁) (hω0₁ : ∀ t, 0 ≤ ω₁ t)
    (hω₁ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a₁ (x - z) - a₁ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₁ ‖z‖ ^ 2))
    (hh₂ : MemLp h₂ 2 volume) (hB₂ : ∀ x, |h₂ x| ≤ B) (hR₂ : ∀ y, R < ‖y‖ → h₂ y = 0)
    (hw₂ : HasWeakGrad h₂ a₂) (ha₂ : MemLp a₂ 2 volume)
    (hωm₂ : Monotone ω₂) (hω0₂ : ∀ t, 0 ≤ ω₂ t)
    (hω₂ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a₂ (x - z) - a₂ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₂ ‖z‖ ^ 2))
    (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0)
    {η₀ : R3 → ℝ} (hη0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η₀) (hη0c : HasCompactSupport η₀)
    (h01 : ∀ x, |η₀ x| ≤ 1) (hone : ∀ x, ‖x‖ ≤ R + 1 → η₀ x = 1)
    (hη : Continuous (fun x => (η₀ x : ℂ))) (hηc : HasCompactSupport (fun x => (η₀ x : ℂ)))
    {T T₀ T' ρ₁ ρ₂ lam : ℝ} (hT : 1 ≤ T) (hT₀ : 1 ≤ T₀) (hT' : 1 ≤ T')
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hlam : 0 < lam)
    (Dd : ℝ → Rot → ℝ≥0∞) (hDm : Measurable (Function.uncurry Dd))
    (hD : ∀ (τ : ℝ) (hτ : τ ∈ Icc T (2 * T)) (U : Rot) (P : PieceData τ (F.map (rotU U).symm)),
      P.η = η₀ → HabRealise6 τ (F.map (rotU U).symm) P.Φ P.DΦ → Dd τ U ≠ ⊤ →
        FrameDataBound hh₁ hB₁ hh₂ hB₂ hT hτ P (norm_rot_e3 he3 U) (Dd τ U).toReal) :
    avgT T (fun τ => dirAvg (trNormQT hη hηc h₁ h₂ T τ) F e3) ≤
      avgT T (fun τ => ∫⁻ U, Dd τ U ∂rotRho) +
        (ENNReal.ofReal (2 * molC B) * (ENNReal.ofReal ((2 * π) ^ 3)⁻¹ * srcBnd T h₁ +
            ENNReal.ofReal ((2 * π) ^ 3)⁻¹ * srcBnd T h₁ +
            (ENNReal.ofReal ((2 * π) ^ 3)⁻¹ * srcBnd T h₂ +
              ENNReal.ofReal ((2 * π) ^ 3)⁻¹ * srcBnd T h₂) +
            ENNReal.ofReal (2 * ∫ x, molVb T h₁ hh₁ B x) +
            ENNReal.ofReal (2 * ∫ x, molVb T h₂ hh₂ B x)) +
          2 * ENNReal.ofReal (∫ x, ‖vB T h₁ h₂ (phiT T₀ h₁ h₂) x‖) +
          ENNReal.ofReal lam * ENNReal.ofReal (T * kRateExplicit B (∫ y, ‖a₁ y‖ ^ 2)
              (∫ y, ‖a₂ y‖ ^ 2) ω₁ ω₂ T T' ρ₁ ρ₂) +
          ENNReal.ofReal lam⁻¹ * (ENNReal.ofReal (3 / (4 * π * T)) *
            cstA B (∫ y, ‖a₁ y‖ ^ 2) (∫ y, ‖a₂ y‖ ^ 2) ω₁ ω₂ T₀)) := by
  have hT0 : 0 < T := by linarith
  have hη1C : ∀ x, ‖x‖ ≤ R + 1 → conj ((η₀ x : ℂ)) * (η₀ x : ℂ) = 1 := fun x hx => by
    simp [hone x hx]
  set φ := phiT T₀ h₁ h₂
  have hφ : Integrable (fun x => φ x) := integrable_phiT hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ T₀
  have hηφ := hηr_phiT hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ T₀ hη1C
  set c := ENNReal.ofReal (2 * molC B)
  set c' := ENNReal.ofReal ((2 * π) ^ 3)⁻¹
  have ms₁p : Measurable (Function.uncurry fun τ U => srcHS (srcWeight η₀ (fun x => (η₀ x : ℂ))
      (molR T (expW h₁) h₁) (molVg T h₁) (molG T (expW h₁) h₁) τ) τ (F.map (rotU U).symm) ((rotU
      U).symm e3)) :=
    measurable_srcHS_srcWeight_rot _ _ _ hη0.continuous hη hηc F e3
  have ms₁m : Measurable (Function.uncurry fun τ U => srcHS (srcWeight η₀ (fun x => conj (η₀ x :
      ℂ)) (molR T (expW h₁) h₁) (molVg T h₁) (molG T (expW h₁) h₁) τ) τ (F.map (rotU U).symm).neg
      ((rotU U).symm e3)) :=
    measurable_srcHS_srcWeight_rot_neg _ _ _ hη0.continuous hη hηc F e3
  have ms₂p : Measurable (Function.uncurry fun τ U => srcHS (srcWeight η₀ (fun x => (η₀ x : ℂ))
      (molR T (expW h₂) h₂) (molVg T h₂) (molG T (expW h₂) h₂) τ) τ (F.map (rotU U).symm) ((rotU
      U).symm e3)) :=
    measurable_srcHS_srcWeight_rot _ _ _ hη0.continuous hη hηc F e3
  have ms₂m : Measurable (Function.uncurry fun τ U => srcHS (srcWeight η₀ (fun x => conj (η₀ x :
      ℂ)) (molR T (expW h₂) h₂) (molVg T h₂) (molG T (expW h₂) h₂) τ) τ (F.map (rotU U).symm).neg
      ((rotU U).symm e3)) :=
    measurable_srcHS_srcWeight_rot_neg _ _ _ hη0.continuous hη hηc F e3
  have hconj : Continuous (fun x => conj (η₀ x : ℂ)) := Complex.continuous_conj.comp hη
  have hconjc : HasCompactSupport (fun x => conj (η₀ x : ℂ)) :=
    hηc.comp_left (g := conj) (map_zero _)
  have hn1 : ∀ x, ‖(η₀ x : ℂ)‖ ≤ 1 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact h01 x
  have hn1' : ∀ x, ‖conj (η₀ x : ℂ)‖ ≤ 1 := fun x => by rw [RCLike.norm_conj]; exact hn1 x
  have hcut : ∀ x, ‖x‖ ≤ R + 1 → (η₀ x : ℂ) * (η₀ x : ℂ) = 1 := fun x hx => by simp [hone x hx]
  have hcut' : ∀ x, ‖x‖ ≤ R + 1 → (η₀ x : ℂ) * conj (η₀ x : ℂ) = 1 := fun x hx => by
    simp [hone x hx]
  have hn13 : inner ℝ F.neg.e1 e3 = 0 := by simp [HabFrame.neg, inner_neg_left, h13]
  have hn23 : inner ℝ F.neg.e2 e3 = 0 := by simp [HabFrame.neg, inner_neg_left, h23]
  have avgP : ∀ {h : R3 → ℝ}, MemLp h 2 volume → (∀ x, |h x| ≤ B) → (∀ y, R < ‖y‖ → h y = 0) →
      avgT T (fun τ => ∫⁻ U, srcHS (srcWeight η₀ (fun x => (η₀ x : ℂ)) (molR T (expW h) h) (molVg
          T h) (molG T (expW h) h) τ) τ (F.map (rotU U).symm) ((rotU U).symm e3) ∂rotRho) ≤ srcBnd
          T h := fun hh hB hR =>
    avg_srcHS_le_srcBnd hη0.continuous hη hηc h01 hn1 hcut hh hB hR hT0 F he3 h13 h23
  have avgM : ∀ {h : R3 → ℝ}, MemLp h 2 volume → (∀ x, |h x| ≤ B) → (∀ y, R < ‖y‖ → h y = 0) →
      avgT T (fun τ => ∫⁻ U, srcHS (srcWeight η₀ (fun x => conj (η₀ x : ℂ)) (molR T (expW h) h)
          (molVg T h) (molG T (expW h) h) τ) τ (F.map (rotU U).symm).neg ((rotU U).symm e3)
          ∂rotRho) ≤ srcBnd T h := fun hh hB hR => by
    simp_rw [frame_map_neg]
    exact avg_srcHS_le_srcBnd hη0.continuous hconj hconjc h01 hn1' hcut' hh hB hR hT0 F.neg he3
      hn13 hn23
  set A : ℝ → Rot → ℝ≥0∞ := fun τ U =>
    frameA η₀ B T τ (F.map (rotU U).symm) ((rotU U).symm e3) h₁ h₂ hh₁ hh₂ φ with hAdef
  set MA : ℝ → Rot → ℝ := fun τ U => (hsKer (kerF (gTil T h₁ a₁ h₂ a₂) (fun x => φ x)) τ
      (F.map (rotU U).symm) ((rotU U).symm e3)).toReal with hMAdef
  have hAm : Measurable (Function.uncurry A) := by
    simp only [hAdef]
    unfold frameA srcA
    exact ((((((ms₁p.const_mul _).add (ms₁m.const_mul _)).add ((ms₂p.const_mul _).add
      (ms₂m.const_mul _))).add measurable_const).add measurable_const).const_mul _).add
      measurable_const
  have key := avgT_dirAvg_le_of_frameBound_rot (Φ := trNormQT hη hηc h₁ h₂ T) hT0 F e3
    (Kmol B h₁ h₂ hh₁ hh₂ T) (measurable_Kmol hh₁ hh₂ T) (Kmol_nonneg hh₁ hh₂ T) A hAm MA Dd hDm
    hlam (fun τ hτ U => by
      by_cases hDt : Dd τ U = ⊤
      · rw [hDt, add_top]; exact le_top
      obtain ⟨P, hPη, hR6⟩ := exists_pieceData (by linarith [hτ.1] : 1 ≤ τ) (F.map (rotU U).symm)
        hη0 hη0c
      refine (trNormQT_le_frameA_err hh₁ hB₁ hR₁ hw₁ ha₁ hh₂ hB₂ hR₂ hw₂ ha₂ hT hτ _
        (norm_rot_e3 he3 U) (inner_rot_e1 h13 U) (inner_rot_e2 h23 U) P hPη hR6 h01 hone φ hφ
        hηφ hη hηc (hD τ hτ U P hPη hR6 hDt)).trans ?_
      gcongr
      exact ENNReal.ofReal_toReal_le)
  refine key.trans ?_
  -- the three averages
  have hAavg : avgT T (fun τ => ∫⁻ U, A τ U ∂rotRho) ≤ c * (c' * srcBnd T h₁ + c' * srcBnd T h₁ +
      (c' * srcBnd T h₂ + c' * srcBnd T h₂) + ENNReal.ofReal (2 * ∫ x, molVb T h₁ hh₁ B x) +
      ENNReal.ofReal (2 * ∫ x, molVb T h₂ hh₂ B x)) +
      2 * ENNReal.ofReal (∫ x, ‖vB T h₁ h₂ φ x‖) := by
    have e := avgT_dir_eq hT0 ms₁p ms₁m ms₂p ms₂m (c := c) (c' := c') ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top (ENNReal.ofReal (2 * ∫ x, molVb T h₁ hh₁ B x))
      (ENNReal.ofReal (2 * ∫ x, molVb T h₂ hh₂ B x)) (2 * ENNReal.ofReal (∫ x, ‖vB T h₁ h₂ φ x‖))
    refine (le_of_eq e).trans ?_
    gcongr
    · exact avgP hh₁ hB₁ hR₁
    · exact avgM hh₁ hB₁ hR₁
    · exact avgP hh₂ hB₂ hR₂
    · exact avgM hh₂ hB₂ hR₂
  have hKavg : avgT T (fun τ => ENNReal.ofReal (Kmol B h₁ h₂ hh₁ hh₂ T τ)) ≤
      ENNReal.ofReal (T * kRateExplicit B (∫ y, ‖a₁ y‖ ^ 2) (∫ y, ‖a₂ y‖ ^ 2) ω₁ ω₂ T T' ρ₁ ρ₂) := by
    refine (avgT_mono_Icc (g := fun _ => ENNReal.ofReal (T * kRateExplicit B (∫ y, ‖a₁ y‖ ^ 2)
      (∫ y, ‖a₂ y‖ ^ 2) ω₁ ω₂ T T' ρ₁ ρ₂)) fun τ hτ => ENNReal.ofReal_le_ofReal
        (Kmol_le_explicit hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂ hω0₂ hω₂
          hT hT' hτ hρ₁ hρ₂)).trans (le_of_eq ?_)
    exact avgT_const hT0 _
  have hMavg : avgT T (fun τ => ∫⁻ U, ENNReal.ofReal (MA τ U) ∂rotRho) ≤
      ENNReal.ofReal (3 / (4 * π * T)) *
        cstA B (∫ y, ‖a₁ y‖ ^ 2) (∫ y, ‖a₂ y‖ ^ 2) ω₁ ω₂ T₀ := by
    have e : ∀ τ, ∫⁻ U, ENNReal.ofReal (MA τ U) ∂rotRho =
        dirAvg (fun F' e' => hsKer (kerF (gTil T h₁ a₁ h₂ a₂) (fun x => φ x)) τ F' e') F e3 :=
      fun τ => by
        unfold dirAvg
        refine lintegral_congr fun U => ENNReal.ofReal_toReal ?_
        exact (besselBound_QA (τ := τ) hη hηc hh₁ hB₁ hR₁ hw₁ ha₁ hh₂ hB₂ hR₂ hw₂ ha₂ _
          (norm_rot_e3 he3 U) (inner_rot_e1 h13 U) (inner_rot_e2 h23 U) hη1C hφ hηφ T).2.ne
    simp_rw [e]
    refine (window_QA_uniform hh₁ hB₁ hR₁ hw₁ ha₁ hh₂ hB₂ hR₂ hw₂ ha₂ hφ hT0 F he3 h23).trans ?_
    rw [lintegral_enorm_sq_eq_vec ha₁, lintegral_enorm_sq_eq_vec ha₂]
    unfold cstA
    gcongr
    exact hdotNegOneSq_phiT_le hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂
        hω0₂ hω₂ hT₀
  gcongr



theorem shape_eq0 (a e s₁ s₂ v₁ v₂ d l k l' m c : ℝ≥0) :
    ENNReal.ofReal a * (ENNReal.ofReal e * ENNReal.ofReal s₁ + ENNReal.ofReal e * ENNReal.ofReal s₁ +
        (ENNReal.ofReal e * ENNReal.ofReal s₂ + ENNReal.ofReal e * ENNReal.ofReal s₂) +
        ENNReal.ofReal (2 * v₁) + ENNReal.ofReal (2 * v₂)) + 2 * ENNReal.ofReal d +
      ENNReal.ofReal l * ENNReal.ofReal k +
      ENNReal.ofReal l' * (ENNReal.ofReal m * ENNReal.ofReal c) =
    ENNReal.ofReal ((a : ℝ) * (e * s₁ + e * s₁ + (e * s₂ + e * s₂) + 2 * v₁ + 2 * v₂) + 2 * d +
      l * k + l' * (m * c)) := by
  rw [show ((a : ℝ) * (e * s₁ + e * s₁ + (e * s₂ + e * s₂) + 2 * v₁ + 2 * v₂) + 2 * d +
      l * k + l' * (m * c)) = ((a * (e * s₁ + e * s₁ + (e * s₂ + e * s₂) + 2 * v₁ + 2 * v₂) +
        2 * d + l * k + l' * (m * c) : ℝ≥0) : ℝ) by push_cast; ring,
    show (2 * (v₁ : ℝ)) = ((2 * v₁ : ℝ≥0) : ℝ) by push_cast; ring,
    show (2 * (v₂ : ℝ)) = ((2 * v₂ : ℝ≥0) : ℝ) by push_cast; ring]
  simp only [ENNReal.ofReal_coe_nnreal]
  push_cast
  ring

set_option maxHeartbeats 1600000 in
-- assembling the explicit rate, frame-dependent data error
/-- **SB6b headline, frame-dependent data error (SB6c interface).** `avg_trNormQT_le` with the
data-error input of `avg_trNormQT_le_ennreal_rot`:
`𝔸_T 𝔼 ‖Q_T‖₁ ≤ stabRate(…) + 𝔸_T 𝔼_U Dd`. -/
theorem avg_trNormQT_le_rot
    (hh₁ : MemLp h₁ 2 volume) (hB₁ : ∀ x, |h₁ x| ≤ B) (hR₁ : ∀ y, R < ‖y‖ → h₁ y = 0)
    (hw₁ : HasWeakGrad h₁ a₁) (ha₁ : MemLp a₁ 2 volume)
    (hωm₁ : Monotone ω₁) (hω0₁ : ∀ t, 0 ≤ ω₁ t)
    (hω₁ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a₁ (x - z) - a₁ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₁ ‖z‖ ^ 2))
    (hh₂ : MemLp h₂ 2 volume) (hB₂ : ∀ x, |h₂ x| ≤ B) (hR₂ : ∀ y, R < ‖y‖ → h₂ y = 0)
    (hw₂ : HasWeakGrad h₂ a₂) (ha₂ : MemLp a₂ 2 volume)
    (hωm₂ : Monotone ω₂) (hω0₂ : ∀ t, 0 ≤ ω₂ t)
    (hω₂ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a₂ (x - z) - a₂ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₂ ‖z‖ ^ 2))
    (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0)
    {η₀ : R3 → ℝ} (hη0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η₀) (hη0c : HasCompactSupport η₀)
    (h01 : ∀ x, |η₀ x| ≤ 1) (hone : ∀ x, ‖x‖ ≤ R + 1 → η₀ x = 1)
    (hη : Continuous (fun x => (η₀ x : ℂ))) (hηc : HasCompactSupport (fun x => (η₀ x : ℂ)))
    {T T₀ T' ρ₁ ρ₂ lam : ℝ} (hT : 1 ≤ T) (hT₀ : 1 ≤ T₀) (hT' : 1 ≤ T')
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hlam : 0 < lam)
    (Dd : ℝ → Rot → ℝ≥0∞) (hDm : Measurable (Function.uncurry Dd))
    (hD : ∀ (τ : ℝ) (hτ : τ ∈ Icc T (2 * T)) (U : Rot) (P : PieceData τ (F.map (rotU U).symm)),
      P.η = η₀ → HabRealise6 τ (F.map (rotU U).symm) P.Φ P.DΦ → Dd τ U ≠ ⊤ →
        FrameDataBound hh₁ hB₁ hh₂ hB₂ hT hτ P (norm_rot_e3 he3 U) (Dd τ U).toReal) :
    avgT T (fun τ => dirAvg (trNormQT hη hηc h₁ h₂ T τ) F e3) ≤
      ENNReal.ofReal (stabRate B (∫ y, ‖a₁ y‖ ^ 2) (∫ y, ‖a₂ y‖ ^ 2) ω₁ ω₂ T T₀ T' ρ₁ ρ₂ lam) +
        avgT T (fun τ => ∫⁻ U, Dd τ U ∂rotRho) := by
  have hT0 : 0 < T := by linarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB₁ 0)
  set A₁ := ∫ y, ‖a₁ y‖ ^ 2
  set A₂ := ∫ y, ‖a₂ y‖ ^ 2
  have hA₁ : 0 ≤ A₁ := integral_nonneg fun _ => sq_nonneg _
  have hA₂ : 0 ≤ A₂ := integral_nonneg fun _ => sq_nonneg _
  refine (avg_trNormQT_le_ennreal_rot hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂
    hω0₂ hω₂ F he3 h13 h23 hη0 hη0c h01 hone hη hηc hT hT₀ hT' hρ₁ hρ₂ hlam Dd hDm hD).trans ?_
  rw [add_comm (avgT T _)]
  gcongr ?_ + _
  have s₁ := srcBnd_le hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hT hρ₁ hρ₂
  have s₂ := srcBnd_le hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂ hω0₂ hω₂ hT hρ₁ hρ₂
  have v₁ := integral_molVb_le_omega hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hT hT'
  have v₂ := integral_molVb_le_omega hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂ hω0₂ hω₂ hT hT'
  have dB := integral_norm_vB_le hh₁ hB₁ hR₁ ha₁ hh₂ hB₂ hR₂ ha₂ T T₀
  have d₁ := dV_le_dVOmega hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂ hω0₂ hω₂ hT
  have d₂ := dV_le_dVOmega hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂ hω0₂ hω₂ hT₀
  have cA := cstA_le (ω₁ := ω₁) (ω₂ := ω₂) hA₁ hA₂ hB0 hω0₁ hω0₂ T₀
  -- nonnegativity of every real entry
  have n₀ : 0 ≤ 2 * molC B := by linarith [W12TraceDecayAssembly3D.one_le_molC B]
  have n₁ := srcOmega_nonneg hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hT hρ₁ hρ₂
  have n₂ := srcOmega_nonneg hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂ hω0₂ hω₂ hT hρ₁ hρ₂
  have nv₁ : 0 ≤ vbOmega B A₁ ω₁ T T' := (integral_nonneg fun x => molVb_nonneg T hh₁ B x).trans v₁
  have nv₂ : 0 ≤ vbOmega B A₂ ω₂ T T' := (integral_nonneg fun x => molVb_nonneg T hh₂ B x).trans v₂
  have nd : 0 ≤ dVOmega B A₁ A₂ ω₁ ω₂ T + dVOmega B A₁ A₂ ω₁ ω₂ T₀ := by
    have := hω0₁ T⁻¹; have := hω0₂ T⁻¹; have := hω0₁ T₀⁻¹; have := hω0₂ T₀⁻¹
    have := molKap_nonneg
    unfold dVOmega; positivity
  have nk : 0 ≤ T * kRateExplicit B A₁ A₂ ω₁ ω₂ T T' ρ₁ ρ₂ :=
    mul_nonneg hT0.le (le_max_left _ _)
  have nc : 0 ≤ cstR B A₁ A₂ ω₁ ω₂ T₀ := by
    have hp : 0 ≤ phiMass B A₁ A₂ ω₁ ω₂ T₀ :=
      add_nonneg (vgMass_nonneg B A₁ ω₁ hA₁ hB0 hω0₁ T₀) (vgMass_nonneg B A₂ ω₂ hA₂ hB0 hω0₂ T₀)
    have := vMax_nonneg B T₀
    unfold cstR; positivity
  calc _ ≤ ENNReal.ofReal (2 * molC B) *
        (ENNReal.ofReal ((2 * π) ^ 3)⁻¹ * ENNReal.ofReal (srcOmega B A₁ ω₁ T ρ₁ ρ₂) +
          ENNReal.ofReal ((2 * π) ^ 3)⁻¹ * ENNReal.ofReal (srcOmega B A₁ ω₁ T ρ₁ ρ₂) +
          (ENNReal.ofReal ((2 * π) ^ 3)⁻¹ * ENNReal.ofReal (srcOmega B A₂ ω₂ T ρ₁ ρ₂) +
            ENNReal.ofReal ((2 * π) ^ 3)⁻¹ * ENNReal.ofReal (srcOmega B A₂ ω₂ T ρ₁ ρ₂)) +
          ENNReal.ofReal (2 * vbOmega B A₁ ω₁ T T') + ENNReal.ofReal (2 * vbOmega B A₂ ω₂ T T')) +
        2 * ENNReal.ofReal (dVOmega B A₁ A₂ ω₁ ω₂ T + dVOmega B A₁ A₂ ω₁ ω₂ T₀) +
        ENNReal.ofReal lam * ENNReal.ofReal (T * kRateExplicit B A₁ A₂ ω₁ ω₂ T T' ρ₁ ρ₂) +
        ENNReal.ofReal lam⁻¹ * (ENNReal.ofReal (3 / (4 * π * T)) *
          ENNReal.ofReal (cstR B A₁ A₂ ω₁ ω₂ T₀)) := by
        gcongr
        first | exact s₁ | exact s₂ | exact cA |
          exact ENNReal.ofReal_le_ofReal (by linarith) | linarith
    _ = _ := shape_eq0 ⟨_, n₀⟩ ⟨((2 * π) ^ 3)⁻¹, by positivity⟩ ⟨_, n₁⟩ ⟨_, n₂⟩ ⟨_, nv₁⟩ ⟨_, nv₂⟩
          ⟨_, nd⟩ ⟨lam, hlam.le⟩ ⟨_, nk⟩ ⟨lam⁻¹, inv_nonneg.2 hlam.le⟩
          ⟨3 / (4 * π * T), by positivity⟩ ⟨_, nc⟩

end Rot

end MathlibExt.Analysis.Scattering.W12StabRate3D
