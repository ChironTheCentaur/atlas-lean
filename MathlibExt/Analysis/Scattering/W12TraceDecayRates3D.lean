/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12SourceTailSplit3D
public import MathlibExt.Analysis.Scattering.W12MollifiedRates3D
public import MathlibExt.Analysis.Scattering.W12MollifiedRate3D
public import MathlibExt.Analysis.Scattering.W12FTWindow3D
public import MathlibExt.Analysis.Scattering.W12PointMassTrace3D
public import MathlibExt.Analysis.Scattering.W12TraceAverage3D

/-!
# The scalar rates of the trace decay (RC1, PT4f-5a)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, proof of Lemma 3.2 (`lem:step7c-w12`): the scalar inputs
of the averaged per-frame bound, for `W^{1,2}` data `h` (`|h| ≤ B`, `h = 0` off `B_R`).

* `tendsto_sq_mul_integral_norm_sq_molR`: `T² ‖r_T‖₂² → 0` (from `T² ‖h − H_T‖₂² → 0`).
* `enorm_qHat_sq_eq`: the source symbol `|q̂|²` is b5's `qSrc` when `η₀ η = 1` on the support.
* `lintegral_rHat_sq_le`: `∫ |r̂|² ≤ (2π)³ ∫ |r|²`.
* `avg_srcHS_le_srcBnd`, `tendsto_srcBnd`: the averaged source Bessel majorants (at `V_g`)
  are `≤ srcBnd T h → 0`.
* `Kmol`, `avgT_Kmol_le`: the rank count `K(T, τ)` of the per-frame bound, `𝔸_T K = o(T)`.
* `phiT`, `exists_phiT`: the fixed potential `φ = W_{T₀}` with `‖W_T − φ‖₁ ≤ ε` for large `T`.

Status: DONE (PT4f-5a).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12TraceDecayRates3D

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
open MathlibExt.Analysis.Scattering.W12SourceTailSplit3D
open MathlibExt.Analysis.Scattering.W12MollifiedRates3D
open MathlibExt.Analysis.Scattering.W12FTWindow3D
open MathlibExt.Analysis.Scattering.W12MollifiedRate3D
open MathlibExt.Analysis.Scattering.W12TraceAverage3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

local notation "L2" => Lp ℂ 2 (volume : Measure R3)

/-! ## Section 1: `T² ‖r_T‖₂² → 0` -/

theorem abs_exp_sub_one_le (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg (by linarith [Real.add_one_le_exp x]), abs_of_nonneg hx]
    have h1 := Real.add_one_le_exp (-x)
    have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos x]
  · rw [abs_of_neg (by linarith [Real.exp_lt_one_iff.2 hx] : Real.exp x - 1 < 0), abs_of_neg hx]
    have h1 := Real.add_one_le_exp x
    have h2 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    nlinarith

variable {h : R3 → ℝ} {a : R3 → R3} {B R : ℝ}

/-- `|r_T| ≤ 2 e^{4B} |h − H_T|` a.e. -/
theorem norm_molR_ae_le (T : ℝ) (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) :
    ∀ᵐ x ∂(volume : Measure R3),
      ‖molR T (expW h) h x‖ ≤ 2 * Real.exp (4 * B) * |h x - molH T h x| := by
  filter_upwards [molCoef_ae' T hh hB hR] with x hx
  rw [hx.1, coefR, Complex.norm_real, Real.norm_eq_abs, molChi, expW]
  have e : Real.exp (2 * h x) * Real.exp (-molH T h x) ^ 2 =
      Real.exp (2 * (h x - molH T h x)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
  rw [e]
  have hH := abs_molH_le T hB x
  have hx := hB x
  have hd : 2 * |h x - molH T h x| ≤ 4 * B := by
    have := abs_sub (h x) (molH T h x)
    linarith
  refine (abs_exp_sub_one_le _).trans ?_
  rw [abs_mul, abs_two]
  have := Real.exp_le_exp.2 hd
  have h0 : 0 ≤ |h x - molH T h x| := abs_nonneg _
  nlinarith [Real.exp_pos (2 * |h x - molH T h x|)]

/-- **`T² ‖r_T‖₂² → 0`.** -/
theorem tendsto_sq_mul_integral_norm_sq_molR (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume) :
    Tendsto (fun T => T ^ 2 * ∫ x, ‖molR T (expW h) h x‖ ^ 2) atTop (𝓝 0) := by
  have hr := tendsto_sq_mul_integral_sq_sub_molH hh hB hR hw ha
  set c : ℝ := (2 * Real.exp (4 * B)) ^ 2
  have hlim : Tendsto (fun T => c * (T ^ 2 * ∫ x, (h x - molH T h x) ^ 2)) atTop (𝓝 0) := by
    simpa using hr.const_mul c
  refine squeeze_zero (fun T => by positivity) (fun T => ?_) hlim
  have hi : Integrable (fun x => c * (h x - molH T h x) ^ 2) := by
    have hm : MemLp (fun x => h x - molH T h x) 2 volume :=
      hh.sub (memLp_molH_and_integral_sq_le T hh).1
    exact (hm.integrable_sq).const_mul c
  have hle : ∫ x, ‖molR T (expW h) h x‖ ^ 2 ≤ c * ∫ x, (h x - molH T h x) ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity) hi ?_
    filter_upwards [norm_molR_ae_le T hh hB hR] with x hx
    have h0 : 0 ≤ ‖molR T (expW h) h x‖ := norm_nonneg _
    calc ‖molR T (expW h) h x‖ ^ 2 ≤ (2 * Real.exp (4 * B) * |h x - molH T h x|) ^ 2 :=
          pow_le_pow_left₀ h0 hx 2
      _ = c * (h x - molH T h x) ^ 2 := by rw [mul_pow, sq_abs]
  calc T ^ 2 * ∫ x, ‖molR T (expW h) h x‖ ^ 2 ≤ T ^ 2 * (c * ∫ x, (h x - molH T h x) ^ 2) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = c * (T ^ 2 * ∫ x, (h x - molH T h x) ^ 2) := by ring

/-! ## Section 2: the source symbols -/

section Symbols

variable {η₀ : R3 → ℝ} {η : R3 → ℂ}

theorem planeFT_neg_eq_fourier (s : R3 → ℂ) (v : R3) :
    planeFT s (-v) = 𝓕 s ((2 * π)⁻¹ • v) := by
  rw [planeFT_eq_fourierInv, Real.fourierInv_eq_fourier_neg, smul_neg, neg_neg]

theorem planeFT_congr_cut {s : R3 → ℂ}
    (hs : ∀ᵐ x ∂(volume : Measure R3), (η₀ x : ℂ) * η x = 1 ∨ s x = 0) (ξ : R3) :
    planeFT (fun x => (η₀ x : ℂ) * s x * η x) ξ = planeFT s ξ := by
  unfold planeFT
  refine integral_congr_ae ?_
  filter_upwards [hs] with x hx
  rcases hx with hx | hx
  · have : (η₀ x : ℂ) * s x * η x = s x * ((η₀ x : ℂ) * η x) := by ring
    rw [this, hx, mul_one]
  · simp [hx]

/-- **`|q̂(v)|² = qSrc V G v`** when `η₀ η = 1` on the support of `V`, `G`. -/
theorem enorm_qHat_sq_eq (V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    (hV : ∀ᵐ x ∂(volume : Measure R3), (η₀ x : ℂ) * η x = 1 ∨ V x = 0)
    (hG : ∀ m, ∀ᵐ x ∂(volume : Measure R3), (η₀ x : ℂ) * η x = 1 ∨ G m x = 0) (v : R3) :
    ‖qHat η₀ η V G v‖ₑ ^ 2 = qSrc V G v := by
  have e : qHat η₀ η V G v = qSrcHat V G ((2 * π)⁻¹ • v) := by
    rw [qHat, qSrcHat, planeFT_congr_cut hV, planeFT_neg_eq_fourier]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [planeFT_congr_cut (hG m), planeFT_neg_eq_fourier, PiLp.smul_apply, smul_eq_mul]
    push_cast
    field_simp
  rw [e, qSrc]

/-- **`∫ |r̂|² ≤ (2π)³ ∫ |r|²`** for `|η₀|, |η| ≤ 1`. -/
theorem lintegral_rHat_sq_le (h0 : Continuous η₀) (hη : Continuous η)
    (h01 : ∀ x, |η₀ x| ≤ 1) (hη1 : ∀ x, ‖η x‖ ≤ 1) (r : Lp ℂ ∞ (volume : Measure R3))
    (hr : Integrable (fun x => r x)) :
    ∫⁻ v, ‖rHat η₀ η r v‖ₑ ^ 2 ≤ ENNReal.ofReal ((2 * π) ^ 3) * ∫⁻ x, ‖r x‖ₑ ^ 2 := by
  set s : R3 → ℂ := fun x => (η₀ x : ℂ) * r x * η x
  have hle : ∀ x, ‖s x‖ ≤ ‖r x‖ := fun x => by
    simp only [s, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |η₀ x| * ‖r x‖ * ‖η x‖ ≤ 1 * ‖r x‖ * 1 := by gcongr <;> simp [h01 x, hη1 x]
      _ = ‖r x‖ := by ring
  have hsm : AEStronglyMeasurable s volume :=
    ((Complex.continuous_ofReal.comp h0).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable r)).mul hη.aestronglyMeasurable
  have hs1 : Integrable s := hr.mono hsm (Eventually.of_forall fun x => hle x)
  have hs2 : MemLp s 2 volume :=
    (memLp_two_of_Linf r hr).of_le hsm (Eventually.of_forall fun x => hle x)
  have e1 : ∫⁻ v, ‖rHat η₀ η r v‖ₑ ^ 2 = ∫⁻ v, ‖planeFT s v‖ₑ ^ 2 := by
    have hneg := (Measure.measurePreserving_neg (volume : Measure R3)).lintegral_comp_emb
      (MeasurableEquiv.neg R3).measurableEmbedding (fun w => ‖planeFT s w‖ₑ ^ 2)
    exact hneg
  rw [e1, ← pairFT_eq_planeFT, lintegral_pairFT_sq hs1 hs2]
  refine mul_le_mul' le_rfl (lintegral_mono fun x => ?_)
  exact pow_le_pow_left₀ (by positivity) (eNorm_le_iff_norm_le.2 (hle x)) 2

end Symbols

/-! ## Section 3: the averaged source majorants vanish -/

section Sources

variable {h : R3 → ℝ} {a : R3 → R3} {B R : ℝ} {η₀ : R3 → ℝ} {η : R3 → ℂ}

/-- The common majorant of the four averaged source bounds at scale `T`. -/
def srcBnd (T : ℝ) (h : R3 → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (248832 / π) * (2 * gammaW T (qSrc (molVg T h) (molG T (expW h) h)) +
    ENNReal.ofReal (288 * T ^ 2) *
      (ENNReal.ofReal ((2 * π) ^ 3) * ∫⁻ x, ‖molR T (expW h) h x‖ₑ ^ 2))

/-- `V_g` and `G_T` vanish off `B_{R+1}`. -/
theorem molVg_molG_far {T : ℝ} (hT : 0 ≤ T) (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) :
    ∀ᵐ x ∂(volume : Measure R3), R + 1 < ‖x‖ →
      (molVg T h : R3 → ℂ) x = 0 ∧ ∀ m, molG T (expW h) h m x = 0 := by
  filter_upwards [molCoef_far T hh hB hR, norm_molVg_ae_le hT hh hB hR] with x hx hg hxR
  obtain ⟨-, hV, hG⟩ := hx hxR
  refine ⟨norm_le_zero_iff.1 ?_, hG⟩
  have := hg.1; rwa [hV, norm_zero] at this

/-- **Averaged source bound** (`srcPlus` form, any cut-off `η` with `η₀ η = 1` on `B_{R+1}`). -/
theorem avg_srcHS_le_srcBnd (h0 : Continuous η₀) (hη : Continuous η) (hηc : HasCompactSupport η)
    (h01 : ∀ x, |η₀ x| ≤ 1) (hη1 : ∀ x, ‖η x‖ ≤ 1)
    (hcut : ∀ x, ‖x‖ ≤ R + 1 → (η₀ x : ℂ) * η x = 1)
    (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B) (hR : ∀ y, R < ‖y‖ → h y = 0)
    {T : ℝ} (hT : 0 < T) (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0) :
    avgT T (fun τ => dirAvg (W12SourceBound3D.srcHS
      (srcWeight η₀ η (molR T (expW h) h) (molVg T h) (molG T (expW h) h) τ) τ) F e3) ≤
      srcBnd T h := by
  refine (avg_srcHS_srcWeight_le _ _ _ h0 hη hηc hT F he3 h13 h23).trans ?_
  have hfar := molVg_molG_far hT.le hh hB hR
  have hq : (fun v => ‖qHat η₀ η (molVg T h) (molG T (expW h) h) v‖ₑ ^ 2) =
      qSrc (molVg T h) (molG T (expW h) h) := by
    funext v
    refine enorm_qHat_sq_eq _ _ ?_ (fun m => ?_) v
    · filter_upwards [hfar] with x hx
      by_cases hxR : ‖x‖ ≤ R + 1
      · exact Or.inl (hcut x hxR)
      · exact Or.inr (hx (not_le.1 hxR)).1
    · filter_upwards [hfar] with x hx
      by_cases hxR : ‖x‖ ≤ R + 1
      · exact Or.inl (hcut x hxR)
      · exact Or.inr ((hx (not_le.1 hxR)).2 m)
  rw [hq, srcBnd]
  gcongr
  exact lintegral_rHat_sq_le h0 hη h01 hη1 _ (integrable_molR T hh hB hR)

/-- **`srcBnd T h → 0`.** -/
theorem tendsto_srcBnd (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume) :
    Tendsto (fun T => srcBnd T h) atTop (𝓝 0) := by
  have hg := tendsto_gammaW_qSrc hh hB hR hw ha
  have hr := tendsto_sq_mul_integral_norm_sq_molR hh hB hR hw ha
  have e : ∀ T, ENNReal.ofReal (288 * T ^ 2) *
      (ENNReal.ofReal ((2 * π) ^ 3) * ∫⁻ x, ‖molR T (expW h) h x‖ₑ ^ 2) =
      ENNReal.ofReal (288 * (2 * π) ^ 3 * (T ^ 2 * ∫ x, ‖molR T (expW h) h x‖ ^ 2)) := by
    intro T
    rw [lintegral_enorm_sq_eq (memLp_two_of_Linf _ (integrable_molR T hh hB hR)),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have h2 : Tendsto (fun T => ENNReal.ofReal (288 * (2 * π) ^ 3 *
      (T ^ 2 * ∫ x, ‖molR T (expW h) h x‖ ^ 2))) atTop (𝓝 0) := by
    have h3 := hr.const_mul (288 * (2 * π) ^ 3)
    rw [mul_zero] at h3
    have := (ENNReal.continuous_ofReal.tendsto 0).comp h3
    simpa [Function.comp_def] using this
  have h1 : Tendsto (fun T => 2 * gammaW T (qSrc (molVg T h) (molG T (expW h) h))) atTop
      (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hg (a := 2) (Or.inr (by norm_num))
  have := ENNReal.Tendsto.const_mul (h1.add h2) (a := ENNReal.ofReal (248832 / π))
    (Or.inr ENNReal.ofReal_ne_top)
  simp only [add_zero, mul_zero] at this
  refine this.congr fun T => ?_
  rw [srcBnd, e]

end Sources

/-! ## Section 4: the rank count is `o(T)` on average -/

section Rank

variable {h₁ h₂ : R3 → ℝ} {a₁ a₂ : R3 → R3} {B R : ℝ}

theorem molDelta_pos (B : ℝ) : 0 < molDelta B := by
  have := one_le_molC B; unfold molDelta; positivity

theorem molDelta'_pos (B : ℝ) : 0 < molDelta' B := by
  have := molU_pos B; unfold molDelta'; positivity

/-- The b5 low-piece constant of one medium at `(T, τ)`. -/
def lowMol (B T τ : ℝ) (h : R3 → ℝ) : ℝ :=
  lowPiecesM (molRad B) τ (molR T (expW h) h) (molVg T h) (molG T (expW h) h)

/-- **The rank count** `K(T, τ)` of the per-frame bound (`trNormQT_le_of_packages_split` with the
packages of `exists_tailPackage_mol`), cut at `0`. -/
def Kmol (B : ℝ) (h₁ h₂ : R3 → ℝ) (hh₁ : MemLp h₁ 2 volume) (hh₂ : MemLp h₂ 2 volume)
    (T τ : ℝ) : ℝ :=
  max 0 (((lowMol B T τ h₁ + lowMol B T τ h₁ + lowMol B T τ h₁) +
      (lowMol B T τ h₂ + lowMol B T τ h₂ + lowMol B T τ h₂)) / molDelta B +
    4 * (τ * ballE (molRad B) / (8 * π ^ 3) *
      ((∫ x, molVb T h₁ hh₁ B x) + ∫ x, molVb T h₂ hh₂ B x)) / molDelta' B)

/-- Its rate: `K(T, τ) ≤ T k(T)` on `[T, 2T]`, `k(T) → 0`. -/
def kRate (B : ℝ) (h₁ h₂ : R3 → ℝ) (hh₁ : MemLp h₁ 2 volume) (hh₂ : MemLp h₂ 2 volume)
    (T : ℝ) : ℝ :=
  max 0 ((3 * (C₁ (molRad B) * 8 * (T ^ 2 * ∫ x, ‖molR T (expW h₁) h₁ x‖ ^ 2) +
        C₂ (molRad B) * 2 * (gammaW T (qSrc (molVg T h₁) (molG T (expW h₁) h₁))).toReal) +
      3 * (C₁ (molRad B) * 8 * (T ^ 2 * ∫ x, ‖molR T (expW h₂) h₂ x‖ ^ 2) +
        C₂ (molRad B) * 2 * (gammaW T (qSrc (molVg T h₂) (molG T (expW h₂) h₂))).toReal)) /
      molDelta B +
    4 * (2 * ballE (molRad B) / (8 * π ^ 3) *
      ((∫ x, molVb T h₁ hh₁ B x) + ∫ x, molVb T h₂ hh₂ B x)) / molDelta' B)

theorem Kmol_nonneg (hh₁ : MemLp h₁ 2 volume) (hh₂ : MemLp h₂ 2 volume) (T τ : ℝ) :
    0 ≤ Kmol B h₁ h₂ hh₁ hh₂ T τ := le_max_left _ _

theorem measurable_Kmol (hh₁ : MemLp h₁ 2 volume) (hh₂ : MemLp h₂ 2 volume) (T : ℝ) :
    Measurable (Kmol B h₁ h₂ hh₁ hh₂ T) := by
  have m₁ := measurable_gammaW_toReal (qSrc (molVg T h₁) (molG T (expW h₁) h₁))
  have m₂ := measurable_gammaW_toReal (qSrc (molVg T h₂) (molG T (expW h₂) h₂))
  unfold Kmol lowMol lowPiecesM
  fun_prop

/-- One medium: `lowMol ≤ T (8 C₁ T²‖r‖² + 2 C₂ Γ_T)` for `τ ∈ [T, 2T]`. -/
theorem lowMol_le (hB : ∀ x, |h₁ x| ≤ B) {T τ : ℝ} (hT : 0 < T) (hτ : τ ∈ Icc T (2 * T))
    (hfin : gammaW T (qSrc (molVg T h₁) (molG T (expW h₁) h₁)) ≠ ⊤) :
    lowMol B T τ h₁ ≤ T * (C₁ (molRad B) * 8 * (T ^ 2 * ∫ x, ‖molR T (expW h₁) h₁ x‖ ^ 2) +
      C₂ (molRad B) * 2 * (gammaW T (qSrc (molVg T h₁) (molG T (expW h₁) h₁))).toReal) := by
  have hR0 : 0 ≤ molRad B := by linarith [one_le_molRad hB]
  have c1 : 0 ≤ C₁ (molRad B) := by have := bodyC_nonneg hR0; unfold C₁; positivity
  have c2 : 0 ≤ C₂ (molRad B) := by have := (convC_pos hR0).le; unfold C₂; positivity
  have hτ0 : 0 < τ := hT.trans_le hτ.1
  have hX : 0 ≤ ∫ x, ‖molR T (expW h₁) h₁ x‖ ^ 2 := integral_nonneg fun x => by positivity
  have hg : (gammaW τ (qSrc (molVg T h₁) (molG T (expW h₁) h₁))).toReal ≤
      (gammaW T (qSrc (molVg T h₁) (molG T (expW h₁) h₁))).toReal :=
    ENNReal.toReal_mono hfin (gammaW_antitone _ hτ.1)
  have hg0 : 0 ≤ (gammaW τ (qSrc (molVg T h₁) (molG T (expW h₁) h₁))).toReal := by positivity
  have h3 : τ ^ 3 ≤ (2 * T) ^ 3 := pow_le_pow_left₀ hτ0.le hτ.2 3
  unfold lowMol lowPiecesM
  have e1 : C₁ (molRad B) * τ ^ 3 * (∫ x, ‖molR T (expW h₁) h₁ x‖ ^ 2) ≤
      T * (C₁ (molRad B) * 8 * (T ^ 2 * ∫ x, ‖molR T (expW h₁) h₁ x‖ ^ 2)) := by
    have : C₁ (molRad B) * τ ^ 3 * (∫ x, ‖molR T (expW h₁) h₁ x‖ ^ 2) ≤
        C₁ (molRad B) * (2 * T) ^ 3 * (∫ x, ‖molR T (expW h₁) h₁ x‖ ^ 2) := by gcongr
    nlinarith
  have e2 : C₂ (molRad B) * τ * (gammaW τ (qSrc (molVg T h₁) (molG T (expW h₁) h₁))).toReal ≤
      T * (C₂ (molRad B) * 2 * (gammaW T (qSrc (molVg T h₁) (molG T (expW h₁) h₁))).toReal) := by
    have : C₂ (molRad B) * τ * (gammaW τ (qSrc (molVg T h₁) (molG T (expW h₁) h₁))).toReal ≤
        C₂ (molRad B) * (2 * T) *
          (gammaW T (qSrc (molVg T h₁) (molG T (expW h₁) h₁))).toReal := by
      gcongr
      exact hτ.2
    nlinarith
  nlinarith

/-- **`K(T, τ) ≤ T k(T)`** on `[T, 2T]`. -/
theorem Kmol_le (hh₁ : MemLp h₁ 2 volume) (hh₂ : MemLp h₂ 2 volume) (hB₁ : ∀ x, |h₁ x| ≤ B)
    (hB₂ : ∀ x, |h₂ x| ≤ B) {T τ : ℝ} (hT : 0 < T) (hτ : τ ∈ Icc T (2 * T))
    (hf₁ : gammaW T (qSrc (molVg T h₁) (molG T (expW h₁) h₁)) ≠ ⊤)
    (hf₂ : gammaW T (qSrc (molVg T h₂) (molG T (expW h₂) h₂)) ≠ ⊤) :
    Kmol B h₁ h₂ hh₁ hh₂ T τ ≤ T * kRate B h₁ h₂ hh₁ hh₂ T := by
  have l₁ := lowMol_le hB₁ hT hτ hf₁
  have l₂ := lowMol_le hB₂ hT hτ hf₂
  have hR0 : 0 ≤ molRad B := by linarith [one_le_molRad hB₁]
  have hE : 0 ≤ ballE (molRad B) := by unfold ballE; positivity
  have hS : 0 ≤ (∫ x, molVb T h₁ hh₁ B x) + ∫ x, molVb T h₂ hh₂ B x :=
    add_nonneg (integral_nonneg fun x => molVb_nonneg T hh₁ B x)
      (integral_nonneg fun x => molVb_nonneg T hh₂ B x)
  have hδ := molDelta_pos B
  have hδ' := molDelta'_pos B
  unfold Kmol kRate
  refine max_le (by positivity) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) hT.le)
  have hτ2 : τ * ballE (molRad B) / (8 * π ^ 3) * ((∫ x, molVb T h₁ hh₁ B x) +
      ∫ x, molVb T h₂ hh₂ B x) ≤ T * (2 * ballE (molRad B) / (8 * π ^ 3) *
        ((∫ x, molVb T h₁ hh₁ B x) + ∫ x, molVb T h₂ hh₂ B x)) := by
    have : τ * ballE (molRad B) / (8 * π ^ 3) ≤ T * (2 * ballE (molRad B) / (8 * π ^ 3)) := by
      rw [show T * (2 * ballE (molRad B) / (8 * π ^ 3)) = (2 * T) * ballE (molRad B) / (8 * π ^ 3)
        by ring]
      gcongr
      exact hτ.2
    have := mul_le_mul_of_nonneg_right this hS
    linarith
  have hA : (lowMol B T τ h₁ + lowMol B T τ h₁ + lowMol B T τ h₁) +
      (lowMol B T τ h₂ + lowMol B T τ h₂ + lowMol B T τ h₂) ≤
      T * (3 * (C₁ (molRad B) * 8 * (T ^ 2 * ∫ x, ‖molR T (expW h₁) h₁ x‖ ^ 2) +
        C₂ (molRad B) * 2 * (gammaW T (qSrc (molVg T h₁) (molG T (expW h₁) h₁))).toReal) +
      3 * (C₁ (molRad B) * 8 * (T ^ 2 * ∫ x, ‖molR T (expW h₂) h₂ x‖ ^ 2) +
        C₂ (molRad B) * 2 * (gammaW T (qSrc (molVg T h₂) (molG T (expW h₂) h₂))).toReal)) := by
    nlinarith
  refine (add_le_add (div_le_div_of_nonneg_right hA hδ.le) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hτ2 (by norm_num : (0 : ℝ) ≤ 4)) hδ'.le)).trans (le_of_eq ?_)
  ring

/-- **`k(T) → 0`.** -/
theorem tendsto_kRate (hh₁ : MemLp h₁ 2 volume) (hB₁ : ∀ x, |h₁ x| ≤ B)
    (hR₁ : ∀ y, R < ‖y‖ → h₁ y = 0) (hw₁ : HasWeakGrad h₁ a₁) (ha₁ : MemLp a₁ 2 volume)
    (hh₂ : MemLp h₂ 2 volume) (hB₂ : ∀ x, |h₂ x| ≤ B)
    (hR₂ : ∀ y, R < ‖y‖ → h₂ y = 0) (hw₂ : HasWeakGrad h₂ a₂) (ha₂ : MemLp a₂ 2 volume) :
    Tendsto (kRate B h₁ h₂ hh₁ hh₂) atTop (𝓝 0) := by
  have x₁ := tendsto_sq_mul_integral_norm_sq_molR hh₁ hB₁ hR₁ hw₁ ha₁
  have x₂ := tendsto_sq_mul_integral_norm_sq_molR hh₂ hB₂ hR₂ hw₂ ha₂
  have g₁ := tendsto_gammaW_qSrc_toReal hh₁ hB₁ hR₁ hw₁ ha₁
  have g₂ := tendsto_gammaW_qSrc_toReal hh₂ hB₂ hR₂ hw₂ ha₂
  have s₁ := tendsto_integral_molVb hh₁ hB₁ hR₁ hw₁ ha₁
  have s₂ := tendsto_integral_molVb hh₂ hB₂ hR₂ hw₂ ha₂
  have hin := ((((x₁.const_mul (C₁ (molRad B) * 8)).add
      (g₁.const_mul (C₂ (molRad B) * 2))).const_mul
    3).add (((x₂.const_mul (C₁ (molRad B) * 8)).add (g₂.const_mul (C₂ (molRad B) * 2))).const_mul
    3)).div_const (molDelta B) |>.add
    ((((s₁.add s₂).const_mul (2 * ballE (molRad B) / (8 * π ^ 3))).const_mul 4).div_const
      (molDelta' B))
  simp only [mul_zero, add_zero, zero_div] at hin
  have := (tendsto_const_nhds (x := (0 : ℝ))).max hin
  rw [max_self] at this
  exact this

/-- **`𝔸_T K = o(T)`**, the form `W12TraceDecay_of_frameBound` takes. -/
theorem avgT_Kmol_le (hh₁ : MemLp h₁ 2 volume) (hB₁ : ∀ x, |h₁ x| ≤ B)
    (hR₁ : ∀ y, R < ‖y‖ → h₁ y = 0) (hw₁ : HasWeakGrad h₁ a₁) (ha₁ : MemLp a₁ 2 volume)
    (hh₂ : MemLp h₂ 2 volume) (hB₂ : ∀ x, |h₂ x| ≤ B)
    (hR₂ : ∀ y, R < ‖y‖ → h₂ y = 0) (hw₂ : HasWeakGrad h₂ a₂) (ha₂ : MemLp a₂ 2 volume)
    (c : ℝ) (hc : 0 < c) : ∀ᶠ T in atTop,
      avgT T (fun τ => ENNReal.ofReal (Kmol B h₁ h₂ hh₁ hh₂ T τ)) ≤ ENNReal.ofReal (c * T) := by
  have hk := tendsto_kRate hh₁ hB₁ hR₁ hw₁ ha₁ hh₂ hB₂ hR₂ hw₂ ha₂ (B := B)
  have g₁ := tendsto_gammaW_qSrc hh₁ hB₁ hR₁ hw₁ ha₁
  have g₂ := tendsto_gammaW_qSrc hh₂ hB₂ hR₂ hw₂ ha₂
  filter_upwards [hk.eventually (ge_mem_nhds hc), g₁.eventually (gt_mem_nhds zero_lt_one),
    g₂.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop 0] with T hkT h1 h2 hT
  refine (avgT_mono_Icc (g := fun _ => ENNReal.ofReal (T * kRate B h₁ h₂ hh₁ hh₂ T))
    fun τ hτ => ENNReal.ofReal_le_ofReal
      (Kmol_le hh₁ hh₂ hB₁ hB₂ hT hτ (ne_top_of_lt h1) (ne_top_of_lt h2))).trans ?_
  rw [avgT_const hT]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

end Rank

/-! ## Section 5: the point-mass potential `W_T − φ` is small in `L¹` -/

section PointMass

variable {h₁ h₂ : R3 → ℝ} {a₁ a₂ : R3 → R3} {B R : ℝ}
  (hh₁ : MemLp h₁ 2 volume) (hB₁ : ∀ x, |h₁ x| ≤ B) (hR₁ : ∀ y, R < ‖y‖ → h₁ y = 0)
  (hw₁ : HasWeakGrad h₁ a₁) (ha₁ : MemLp a₁ 2 volume)
  (hh₂ : MemLp h₂ 2 volume) (hB₂ : ∀ x, |h₂ x| ≤ B) (hR₂ : ∀ y, R < ‖y‖ → h₂ y = 0)
  (hw₂ : HasWeakGrad h₂ a₂) (ha₂ : MemLp a₂ 2 volume)

/-- The fixed potential `φ = W_{T₀} = V_{1,T₀} − V_{2,T₀}`. -/
def phiT (T₀ : ℝ) (h₁ h₂ : R3 → ℝ) : Lp ℂ ∞ (volume : Measure R3) :=
  molV T₀ (expW h₁) h₁ - molV T₀ (expW h₂) h₂

include hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ in
theorem integrable_phiT (T₀ : ℝ) : Integrable (fun x => phiT T₀ h₁ h₂ x) :=
  ((integrable_molV T₀ hh₁ hB₁ hR₁).sub (integrable_molV T₀ hh₂ hB₂ hR₂)).congr
    (Lp.coeFn_sub _ _).symm

include hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ in
theorem memLp_phiT (T₀ : ℝ) : MemLp (fun x => phiT T₀ h₁ h₂ x) 2 volume :=
  memLp_two_of_Linf _ (integrable_phiT hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ T₀)

include hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ in
theorem hηr_phiT (T₀ : ℝ) {η : R3 → ℂ} (hη1 : ∀ x, ‖x‖ ≤ R + 1 → conj (η x) * η x = 1) :
    ∀ᵐ x ∂(volume : Measure R3), conj (η x) * η x = 1 ∨ phiT T₀ h₁ h₂ x = 0 := by
  filter_upwards [molCoef_hηr T₀ hh₁ hB₁ hR₁ hη1, molCoef_hηr T₀ hh₂ hB₂ hR₂ hη1,
    Lp.coeFn_sub (molV T₀ (expW h₁) h₁) (molV T₀ (expW h₂) h₂)] with x e1 e2 e3
  rcases e1 with e1 | e1
  · exact Or.inl e1
  rcases e2 with e2 | e2
  · exact Or.inl e2
  refine Or.inr ?_
  rw [phiT, e3, Pi.sub_apply, e1.2.1, e2.2.1, sub_zero]

/-- The `L¹` defect of the two potentials at scale `T`. -/
def dV (T : ℝ) (h₁ h₂ : R3 → ℝ) (a₁ a₂ : R3 → R3) : ℝ :=
  (∫ x, ‖molV T (expW h₁) h₁ x - limW a₁ x‖) + ∫ x, ‖molV T (expW h₂) h₂ x - limW a₂ x‖

include hh₁ hB₁ hR₁ hw₁ ha₁ hh₂ hB₂ hR₂ hw₂ ha₂ in
theorem tendsto_dV : Tendsto (fun T => dV T h₁ h₂ a₁ a₂) atTop (𝓝 0) := by
  have := (tendsto_molV hh₁ hB₁ hR₁ hw₁ ha₁).add (tendsto_molV hh₂ hB₂ hR₂ hw₂ ha₂)
  rw [add_zero] at this
  exact this

include hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ ha₁ ha₂ in
/-- `‖W_T − W_{T₀}‖₁ ≤ d(T) + d(T₀)`. -/
theorem integral_norm_vB_le (T T₀ : ℝ) :
    ∫ x, ‖vB T h₁ h₂ (phiT T₀ h₁ h₂) x‖ ≤ dV T h₁ h₂ a₁ a₂ + dV T₀ h₁ h₂ a₁ a₂ := by
  have i : ∀ (S : ℝ) (h : R3 → ℝ) (a : R3 → R3), MemLp h 2 volume → (∀ x, |h x| ≤ B) →
      (∀ y, R < ‖y‖ → h y = 0) → MemLp a 2 volume →
      Integrable (fun x => ‖molV S (expW h) h x - limW a x‖) := fun S h a hh hB hR ha =>
    ((integrable_molV S hh hB hR).sub (integrable_limW ha)).norm
  have hi := (((i T h₁ a₁ hh₁ hB₁ hR₁ ha₁).add (i T h₂ a₂ hh₂ hB₂ hR₂ ha₂)).add
    (i T₀ h₁ a₁ hh₁ hB₁ hR₁ ha₁)).add (i T₀ h₂ a₂ hh₂ hB₂ hR₂ ha₂)
  have hle : ∫ x, ‖vB T h₁ h₂ (phiT T₀ h₁ h₂) x‖ ≤ ∫ x,
      (‖molV T (expW h₁) h₁ x - limW a₁ x‖ + ‖molV T (expW h₂) h₂ x - limW a₂ x‖ +
        ‖molV T₀ (expW h₁) h₁ x - limW a₁ x‖ + ‖molV T₀ (expW h₂) h₂ x - limW a₂ x‖) := by
    refine integral_mono_ae (integrable_vB hh₁ hB₁ hR₁ hh₂ hB₂ hR₂
      (integrable_phiT hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ T₀) T).norm hi ?_
    filter_upwards [ae_vB T h₁ h₂ (phiT T₀ h₁ h₂),
      Lp.coeFn_sub (molV T₀ (expW h₁) h₁) (molV T₀ (expW h₂) h₂)] with x e1 e2
    rw [e1, wT, phiT, e2, Pi.sub_apply]
    set p := molV T (expW h₁) h₁ x - limW a₁ x
    set q := molV T (expW h₂) h₂ x - limW a₂ x
    set p0 := molV T₀ (expW h₁) h₁ x - limW a₁ x
    set q0 := molV T₀ (expW h₂) h₂ x - limW a₂ x
    have e : molV T (expW h₁) h₁ x - molV T (expW h₂) h₂ x -
        (molV T₀ (expW h₁) h₁ x - molV T₀ (expW h₂) h₂ x) = p - q - (p0 - q0) := by
      simp only [p, q, p0, q0]; ring
    rw [e]
    calc ‖p - q - (p0 - q0)‖ ≤ ‖p - q‖ + ‖p0 - q0‖ := norm_sub_le _ _
      _ ≤ (‖p‖ + ‖q‖) + (‖p0‖ + ‖q0‖) := add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
      _ = _ := by ring
  refine hle.trans (le_of_eq ?_)
  rw [integral_add, integral_add, integral_add]
  · simp only [dV]; ring
  · exact i T h₁ a₁ hh₁ hB₁ hR₁ ha₁
  · exact i T h₂ a₂ hh₂ hB₂ hR₂ ha₂
  · exact (i T h₁ a₁ hh₁ hB₁ hR₁ ha₁).add (i T h₂ a₂ hh₂ hB₂ hR₂ ha₂)
  · exact i T₀ h₁ a₁ hh₁ hB₁ hR₁ ha₁
  · exact ((i T h₁ a₁ hh₁ hB₁ hR₁ ha₁).add (i T h₂ a₂ hh₂ hB₂ hR₂ ha₂)).add
      (i T₀ h₁ a₁ hh₁ hB₁ hR₁ ha₁)
  · exact i T₀ h₂ a₂ hh₂ hB₂ hR₂ ha₂

include hh₁ hB₁ hR₁ hw₁ ha₁ hh₂ hB₂ hR₂ hw₂ ha₂ in
/-- **Choice of `φ`**: for `ε > 0` some `T₀ ≥ 1` has `‖W_T − W_{T₀}‖₁ ≤ ε` for all large `T`. -/
theorem exists_phiT (ε : ℝ) (hε : 0 < ε) : ∃ T₀ : ℝ, 1 ≤ T₀ ∧
    ∀ᶠ T in atTop, ∫ x, ‖vB T h₁ h₂ (phiT T₀ h₁ h₂) x‖ ≤ ε := by
  have hd := tendsto_dV hh₁ hB₁ hR₁ hw₁ ha₁ hh₂ hB₂ hR₂ hw₂ ha₂
  have hev := hd.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨T₀, hT₀⟩ := (hev.and (eventually_ge_atTop 1)).exists
  refine ⟨T₀, hT₀.2, ?_⟩
  filter_upwards [hev] with T hT
  have := integral_norm_vB_le hh₁ hB₁ hR₁ ha₁ hh₂ hB₂ hR₂ ha₂ T T₀
  linarith [hT₀.1]

end PointMass

end MathlibExt.Analysis.Scattering.W12TraceDecayRates3D
