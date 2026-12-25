/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12StabFinalSmooth3D

/-!
# An explicit logarithmic rate for rough `W^{1,2}` Calderón stability (SB6e)

CAL-STAB-ROUGH-W12-3D, SB6e. For the class of conductivities `c ≤ γ ≤ C`, `γ = 1` off `B_R`,
`γ ∈ W^{1,2}`, whose `a = ∇ log √γ` has `‖a‖₂² ≤ Ā` and the `L²` translation modulus
`‖a(· − z) − a‖₂ ≤ M ‖z‖^s` (`0 < s ≤ 1`), `stability_w12_log_rate` gives constants `C₀, δ₀ > 0`
depending only on `(c, C, R, Ā, M, s, L)` such that `δ`-close weak Dirichlet-to-Neumann data
(`δ ≤ δ₀`) force `e^{-K} ‖a₁ − a₂‖₂² ≤ C₀ (log 1/δ)^{-s³/576}`.

Route: `stability_w12_smooth_closed_explicit` with the modulus `ω(t) = M t^s`, then
(1) monotonicity of `finalBoundSmooth` in `‖a_j‖₂²` (so the bound is uniform on the class),
(2) the real form `finalBoundSmoothR` of the bound,
(3) the schedule `T = log(1/δ)/(12L)`, `ρ = λ = T^{s²/192}`, `T₀ = T^{s/24}`, `T' = T^{1/6}`,
`ρ₁ = T^{1/2}`, `ρ₂ = T^{1/3}`, `λ_A = T^{s/6 − 1}`, `T₁ = T^{s²/1152}`, under which every term
of the bound is `O(T^{-s³/576})` (power-law bookkeeping `Pw`), the data term being
`e^{-6LT} · poly(T)`.
The exponent is not optimised (the LP of `num/rate_exponent.py` gives `θ ≈ 0.0076` at `s = 1`;
`s³/576 ≈ 0.0017`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12StabLogRate3D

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
open MathlibExt.Analysis.Scattering.W12StabFinalSmooth3D
open Asymptotics

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Power-law bookkeeping -/

/-- `f` grows at most like `T ^ e` at `+∞`. -/
def Pw (e : ℝ) (f : ℝ → ℝ) : Prop := f =O[atTop] fun T => T ^ e

theorem pw_rpow (e : ℝ) : Pw e fun T => T ^ e := isBigO_refl _ _

theorem Pw.mono {e e' : ℝ} {f : ℝ → ℝ} (h : Pw e f) (he : e ≤ e') : Pw e' f := by
  refine h.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop 1] with T hT
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le hT he

theorem Pw.add {e : ℝ} {f g : ℝ → ℝ} (hf : Pw e f) (hg : Pw e g) : Pw e (fun T => f T + g T) :=
  IsBigO.add hf hg

theorem Pw.add' {e₁ e₂ e : ℝ} {f g : ℝ → ℝ} (hf : Pw e₁ f) (hg : Pw e₂ g) (h₁ : e₁ ≤ e)
    (h₂ : e₂ ≤ e) : Pw e (fun T => f T + g T) := (hf.mono h₁).add (hg.mono h₂)

theorem Pw.mul {e₁ e₂ : ℝ} {f g : ℝ → ℝ} (hf : Pw e₁ f) (hg : Pw e₂ g) :
    Pw (e₁ + e₂) (fun T => f T * g T) := by
  refine (IsBigO.mul hf hg).congr' (EventuallyEq.refl _ _) ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  simp [Real.rpow_add hT]

theorem pw_const (c : ℝ) : Pw 0 fun _ => c := by
  unfold Pw; simp only [Real.rpow_zero]; exact isBigO_const_const c one_ne_zero _

theorem Pw.const_mul {e : ℝ} {f : ℝ → ℝ} (hf : Pw e f) (c : ℝ) : Pw e (fun T => c * f T) := by
  simpa using (pw_const c).mul hf

theorem Pw.mul_const {e : ℝ} {f : ℝ → ℝ} (hf : Pw e f) (c : ℝ) : Pw e (fun T => f T * c) := by
  simpa using hf.mul (pw_const c)

theorem Pw.congr {e : ℝ} {f g : ℝ → ℝ} (hf : Pw e f) (h : ∀ᶠ T in atTop, f T = g T) : Pw e g :=
  hf.congr' h (EventuallyEq.refl _ _)

theorem Pw.pow_two {e : ℝ} {f : ℝ → ℝ} (hf : Pw e f) : Pw (2 * e) (fun T => f T ^ 2) := by
  simpa [two_mul, sq] using hf.mul hf

theorem Pw.max_zero {e : ℝ} {f : ℝ → ℝ} (hf : Pw e f) : Pw e (fun T => max 0 (f T)) := by
  refine (IsBigO.of_bound 1 (Eventually.of_forall fun T => ?_)).trans hf
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total 0 (f T) with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h]; simp

theorem Pw.sqrt {e : ℝ} {f : ℝ → ℝ} (hf : Pw e f) : Pw (e / 2) (fun T => √(f T)) := by
  obtain ⟨C, hC⟩ := hf.bound
  refine IsBigO.of_bound (√(max C 0)) ?_
  filter_upwards [hC, eventually_gt_atTop 0] with T h hT
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity)]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hT.le _), Real.norm_eq_abs] at h
  have h' : f T ≤ max C 0 * T ^ e :=
    (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hT.le _)))
  calc √(f T) ≤ √(max C 0 * T ^ e) := Real.sqrt_le_sqrt h'
    _ = √(max C 0) * T ^ (e / 2) := by
      rw [Real.sqrt_mul (le_max_right _ _), Real.sqrt_eq_rpow (T ^ e), ← Real.rpow_mul hT.le]; ring_nf

theorem Pw.inv_rpow {a : ℝ} : Pw (-a) fun T => (T ^ a)⁻¹ :=
  (pw_rpow (-a)).congr (by filter_upwards [eventually_gt_atTop 0] with T hT; rw [Real.rpow_neg hT.le])

theorem Pw.inv : Pw (-1) fun T : ℝ => T⁻¹ :=
  (pw_rpow (-1)).congr (by filter_upwards [eventually_gt_atTop 0] with T hT; rw [Real.rpow_neg_one])

theorem pw_id : Pw 1 fun T : ℝ => T :=
  (pw_rpow 1).congr (Eventually.of_forall fun T => Real.rpow_one T)

/-- exponential decay beats every power. -/
theorem Pw.exp_mul {k b : ℝ} (hb : 0 < b) {f : ℝ → ℝ} (hf : Pw k f) (e : ℝ) :
    Pw e (fun T => Real.exp (-(b * T)) * f T) := by
  have h1 : (fun T : ℝ => T ^ (k - e)) =o[atTop] fun T => Real.exp (b * T) :=
    isLittleO_rpow_exp_pos_mul_atTop (k - e) hb
  have h2 : (fun T : ℝ => Real.exp (-(b * T)) * T ^ (k - e)) =O[atTop] fun _ => (1 : ℝ) := by
    refine (h1.isBigO.mul (isBigO_refl (fun T => Real.exp (-(b * T))) atTop)).congr'
      ?_ ?_
    · exact Eventually.of_forall fun T => by ring
    · exact Eventually.of_forall fun T => by simp [← Real.exp_add]
  have h3 : Pw (0 + e) (fun T => (Real.exp (-(b * T)) * T ^ (k - e)) * T ^ e) :=
    (show Pw 0 _ by unfold Pw; simpa using h2).mul (pw_rpow e)
  have h4 : Pw (0 + e) (fun T => Real.exp (-(b * T)) * T ^ k) := h3.congr (by
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [mul_assoc, ← Real.rpow_add hT]; ring_nf)
  rw [zero_add] at h4
  exact (isBigO_refl (fun T => Real.exp (-(b * T))) atTop).mul hf |>.trans (by simpa [Pw] using h4)


theorem pw_zero_of_bound {f : ℝ → ℝ} (K : ℝ) (h : ∀ᶠ T in atTop, |f T| ≤ K) : Pw 0 f := by
  refine IsBigO.of_bound K ?_
  filter_upwards [h] with T hT
  simpa using hT

/-! ## Monotonicity of the bound in `‖a_j‖₂²` -/

section Mono

variable {B : ℝ} {ω : ℝ → ℝ}

theorem c1_nonneg' (hB : 0 ≤ B) : 0 ≤ C₁ (molRad B) := by
  have := bodyC_nonneg (le_trans zero_le_one (one_le_molRad (h := fun _ : R3 => (0 : ℝ))
    (by simpa using hB)))
  unfold C₁; positivity

theorem c2_nonneg' (hB : 0 ≤ B) : 0 ≤ C₂ (molRad B) := by
  have := (convC_pos (le_trans zero_le_one (one_le_molRad (h := fun _ : R3 => (0 : ℝ))
    (by simpa using hB)))).le
  unfold C₂; positivity

theorem ballE_nonneg' (hB : 0 ≤ B) : 0 ≤ ballE (molRad B) := by
  have := le_trans zero_le_one (one_le_molRad (h := fun _ : R3 => (0 : ℝ)) (by simpa using hB))
  unfold ballE; positivity

theorem molC_nonneg' (B : ℝ) : 0 ≤ molC B := by
  unfold molC; exact le_trans zero_le_one ((le_max_left _ _).trans (le_max_left _ _))

theorem gL2_nonneg' (B : ℝ) (ω : ℝ → ℝ) (T : ℝ) : 0 ≤ gL2 B ω T := by unfold gL2; positivity

theorem vgMass_monoA (hB : 0 ≤ B) (hω0 : ∀ t, 0 ≤ ω t) {A A' : ℝ} (h : A ≤ A') (T : ℝ) :
    vgMass B A ω T ≤ vgMass B A' ω T := by
  have := molKap_nonneg; have := hω0 T⁻¹
  unfold vgMass; gcongr

theorem gamOmega_monoA (hB : 0 ≤ B) (hω0 : ∀ t, 0 ≤ ω t) {A A' : ℝ} (hA : 0 ≤ A) (h : A ≤ A')
    {T ρ₁ ρ₂ : ℝ} (hT : 0 ≤ T) (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) :
    gamOmega B A ω T ρ₁ ρ₂ ≤ gamOmega B A' ω T ρ₁ ρ₂ := by
  have h1 := vgMass_monoA hB hω0 h T
  have h0 := vgMass_nonneg B A ω hA hB hω0 T
  unfold gamOmega; gcongr

theorem gamOmegaV_monoA (hB : 0 ≤ B) (hω0 : ∀ t, 0 ≤ ω t) {A A' : ℝ} (hA : 0 ≤ A) (h : A ≤ A')
    {T ρ₁ ρ₂ : ℝ} (hT : 0 ≤ T) (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) :
    gamOmegaV B A ω T ρ₁ ρ₂ ≤ gamOmegaV B A' ω T ρ₁ ρ₂ := by
  have h1 := vgMass_monoA hB hω0 h T
  have h0 := vgMass_nonneg B A ω hA hB hω0 T
  have := vMax_nonneg B T
  unfold gamOmegaV; gcongr

theorem vbOmega_monoA {A A' : ℝ} (hA : 0 ≤ A) (h : A ≤ A') {T T' : ℝ} (hT : 0 ≤ T)
    (hT' : 0 ≤ T') : vbOmega B A ω T T' ≤ vbOmega B A' ω T T' := by
  have : 0 ≤ ∫ y : R3, molKer 1 y ^ 2 := integral_nonneg fun _ => sq_nonneg _
  unfold vbOmega; gcongr

theorem srcOmega_monoA (hB : 0 ≤ B) (hω0 : ∀ t, 0 ≤ ω t) {A A' : ℝ} (hA : 0 ≤ A) (h : A ≤ A')
    {T ρ₁ ρ₂ : ℝ} (hT : 0 ≤ T) (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) :
    srcOmega B A ω T ρ₁ ρ₂ ≤ srcOmega B A' ω T ρ₁ ρ₂ := by
  have := gamOmega_monoA hB hω0 hA h hT hρ₁ hρ₂
  unfold srcOmega; gcongr

theorem srcOmegaV_monoA (hB : 0 ≤ B) (hω0 : ∀ t, 0 ≤ ω t) {A A' : ℝ} (hA : 0 ≤ A) (h : A ≤ A')
    {T ρ₁ ρ₂ : ℝ} (hT : 0 ≤ T) (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) :
    srcOmegaV B A ω T ρ₁ ρ₂ ≤ srcOmegaV B A' ω T ρ₁ ρ₂ := by
  have := gamOmegaV_monoA hB hω0 hA h hT hρ₁ hρ₂
  unfold srcOmegaV; gcongr

variable {ω₁ ω₂ : ℝ → ℝ}

theorem dVOmega_monoA (hB : 0 ≤ B) (hω₁ : ∀ t, 0 ≤ ω₁ t) (hω₂ : ∀ t, 0 ≤ ω₂ t)
    {A₁ A₂ A₁' A₂' : ℝ} (h₁ : A₁ ≤ A₁') (h₂ : A₂ ≤ A₂') (S : ℝ) :
    dVOmega B A₁ A₂ ω₁ ω₂ S ≤ dVOmega B A₁' A₂' ω₁ ω₂ S := by
  have := molKap_nonneg; have := hω₁ S⁻¹; have := hω₂ S⁻¹
  unfold dVOmega; gcongr

theorem kRateExplicit_monoA (hB : 0 ≤ B) (hω₁ : ∀ t, 0 ≤ ω₁ t) (hω₂ : ∀ t, 0 ≤ ω₂ t)
    {A₁ A₂ A₁' A₂' : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (h₁ : A₁ ≤ A₁') (h₂ : A₂ ≤ A₂')
    {T T' ρ₁ ρ₂ : ℝ} (hT : 0 ≤ T) (hT' : 0 ≤ T') (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) :
    kRateExplicit B A₁ A₂ ω₁ ω₂ T T' ρ₁ ρ₂ ≤ kRateExplicit B A₁' A₂' ω₁ ω₂ T T' ρ₁ ρ₂ := by
  have := gamOmega_monoA hB hω₁ hA₁ h₁ hT hρ₁ hρ₂
  have := gamOmega_monoA hB hω₂ hA₂ h₂ hT hρ₁ hρ₂
  have := vbOmega_monoA (B := B) (ω := ω₁) hA₁ h₁ hT hT'
  have := vbOmega_monoA (B := B) (ω := ω₂) hA₂ h₂ hT hT'
  have := c1_nonneg' hB; have := c2_nonneg' hB; have := ballE_nonneg' hB
  have : 0 ≤ molDelta B := by unfold molDelta; positivity
  have : 0 ≤ molDelta' B := by unfold molDelta'; positivity
  unfold kRateExplicit; gcongr

theorem phiMass_monoA (hB : 0 ≤ B) (hω₁ : ∀ t, 0 ≤ ω₁ t) (hω₂ : ∀ t, 0 ≤ ω₂ t)
    {A₁ A₂ A₁' A₂' : ℝ} (h₁ : A₁ ≤ A₁') (h₂ : A₂ ≤ A₂') (T₀ : ℝ) :
    phiMass B A₁ A₂ ω₁ ω₂ T₀ ≤ phiMass B A₁' A₂' ω₁ ω₂ T₀ := by
  unfold phiMass; gcongr
  · exact vgMass_monoA hB hω₁ h₁ T₀
  · exact vgMass_monoA hB hω₂ h₂ T₀

theorem cstR_monoA (hB : 0 ≤ B) (hω₁ : ∀ t, 0 ≤ ω₁ t) (hω₂ : ∀ t, 0 ≤ ω₂ t)
    {A₁ A₂ A₁' A₂' : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (h₁ : A₁ ≤ A₁') (h₂ : A₂ ≤ A₂') (T₀ : ℝ) :
    cstR B A₁ A₂ ω₁ ω₂ T₀ ≤ cstR B A₁' A₂' ω₁ ω₂ T₀ := by
  have := phiMass_monoA hB hω₁ hω₂ h₁ h₂ T₀
  have : 0 ≤ phiMass B A₁ A₂ ω₁ ω₂ T₀ := by
    unfold phiMass
    exact add_nonneg (vgMass_nonneg B A₁ ω₁ hA₁ hB hω₁ T₀) (vgMass_nonneg B A₂ ω₂ hA₂ hB hω₂ T₀)
  have := vMax_nonneg B T₀
  unfold cstR; gcongr

theorem stabRate_monoA (hB : 0 ≤ B) (hω₁ : ∀ t, 0 ≤ ω₁ t) (hω₂ : ∀ t, 0 ≤ ω₂ t)
    {A₁ A₂ A₁' A₂' : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (h₁ : A₁ ≤ A₁') (h₂ : A₂ ≤ A₂')
    {T T₀ T' ρ₁ ρ₂ lam : ℝ} (hT : 0 ≤ T) (hT' : 0 ≤ T') (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (hlam : 0 ≤ lam) :
    stabRate B A₁ A₂ ω₁ ω₂ T T₀ T' ρ₁ ρ₂ lam ≤ stabRate B A₁' A₂' ω₁ ω₂ T T₀ T' ρ₁ ρ₂ lam := by
  have := srcOmega_monoA hB hω₁ hA₁ h₁ hT hρ₁ hρ₂
  have := srcOmega_monoA hB hω₂ hA₂ h₂ hT hρ₁ hρ₂
  have := vbOmega_monoA (B := B) (ω := ω₁) hA₁ h₁ hT hT'
  have := vbOmega_monoA (B := B) (ω := ω₂) hA₂ h₂ hT hT'
  have := dVOmega_monoA hB hω₁ hω₂ h₁ h₂ T
  have := dVOmega_monoA hB hω₁ hω₂ h₁ h₂ T₀
  have := kRateExplicit_monoA hB hω₁ hω₂ hA₁ hA₂ h₁ h₂ hT hT' hρ₁ hρ₂
  have := cstR_monoA hB hω₁ hω₂ hA₁ hA₂ h₁ h₂ T₀
  have := molC_nonneg' B
  unfold stabRate; gcongr

theorem kerOmega_monoA (hω0 : ∀ t, 0 ≤ ω t) (R : ℝ) {A A' : ℝ} (hA : 0 ≤ A) (h : A ≤ A')
    {ρ T : ℝ} (hρ : 0 ≤ ρ) (hT : 0 ≤ T) (hB : 0 ≤ B) :
    kerOmega B R A ω ρ T ≤ kerOmega B R A' ω ρ T := by
  have := molKap_nonneg; have := hω0 T⁻¹; have := volB_nonneg R
  unfold kerOmega kerErr symLip; gcongr

theorem kerOmega_nonneg' (hω0 : ∀ t, 0 ≤ ω t) (R : ℝ) {A : ℝ} (hA : 0 ≤ A)
    {ρ T : ℝ} (hρ : 0 ≤ ρ) (hT : 0 ≤ T) (hB : 0 ≤ B) : 0 ≤ kerOmega B R A ω ρ T := by
  have := molKap_nonneg; have := hω0 T⁻¹; have := volB_nonneg R
  unfold kerOmega kerErr symLip; positivity

theorem symM_monoA (R : ℝ) {A₁ A₂ A₁' A₂' : ℝ} (h₁ : A₁ ≤ A₁') (h₂ : A₂ ≤ A₂') {ρ : ℝ}
    (hρ : 0 ≤ ρ) : symM R A₁ A₂ ρ ≤ symM R A₁' A₂' ρ := by
  have := volB_nonneg R
  unfold symM; gcongr

theorem epsU_monoA {A A' : ℝ} (hA : 0 ≤ A) (h : A ≤ A') {lam : ℝ} (hlam : 0 ≤ lam) (T : ℝ) :
    epsU A ω lam T ≤ epsU A' ω lam T := by
  have := molEps_pos T
  have : 0 ≤ ∫ y : R3, molKer 1 y ^ 2 := integral_nonneg fun _ => sq_nonneg _
  unfold epsU; gcongr

theorem dataOmega_monoA (hB : 0 ≤ B) (hω₁ : ∀ t, 0 ≤ ω₁ t) (hω₂ : ∀ t, 0 ≤ ω₂ t)
    {A₁ A₂ A₁' A₂' : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (h₁ : A₁ ≤ A₁') (h₂ : A₂ ≤ A₂')
    {T L δ N₁ N₂ I ρ₁ ρ₂ : ℝ} (hδ : 0 ≤ δ) (hT : 0 ≤ T) (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) :
    dataOmega B A₁ A₂ ω₁ ω₂ T L δ N₁ N₂ I ρ₁ ρ₂ ≤ dataOmega B A₁' A₂' ω₁ ω₂ T L δ N₁ N₂ I ρ₁ ρ₂ := by
  have := srcOmegaV_monoA hB hω₁ hA₁ h₁ hT hρ₁ hρ₂
  have := srcOmegaV_monoA hB hω₂ hA₂ h₂ hT hρ₁ hρ₂
  have := dataCoefB_nonneg (B := B) (T := T) (L := L) (N₁ := N₁) (N₂ := N₂) (I := I) hδ
  unfold dataOmega; gcongr

/-- `finalBoundSmooth` is monotone in `‖a_j‖₂²` and in the data term. -/
theorem finalBoundSmooth_monoA {c₁ C₁ c₂ C₂ R : ℝ} (hω₁ : ∀ t, 0 ≤ ω₁ t) (hω₂ : ∀ t, 0 ≤ ω₂ t)
    {A₁ A₂ A₁' A₂' : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (h₁ : A₁ ≤ A₁') (h₂ : A₂ ≤ A₂')
    {T T₀ T' ρ₁ ρ₂ lamA ρ lam T₁ : ℝ} (hT : 0 ≤ T) (hT' : 0 ≤ T') (hρ₁ : 0 ≤ ρ₁)
    (hρ₂ : 0 ≤ ρ₂) (hlamA : 0 ≤ lamA) (hρ : 0 ≤ ρ) (hlam : 0 ≤ lam) {D D' : ℝ≥0∞} (hD : D ≤ D') :
    finalBoundSmooth c₁ C₁ c₂ C₂ R A₁ A₂ ω₁ ω₂ T T₀ T' ρ₁ ρ₂ lamA ρ lam T₁ D ≤
      finalBoundSmooth c₁ C₁ c₂ C₂ R A₁' A₂' ω₁ ω₂ T T₀ T' ρ₁ ρ₂ lamA ρ lam T₁ D' := by
  have hB := energyK_nonneg c₁ C₁ c₂ C₂
  have := symM_monoA R h₁ h₂ (ρ := 2 * π * (2 * ρ)) (by positivity)
  have := stabRate_monoA hB hω₁ hω₂ hA₁ hA₂ h₁ h₂ (T₀ := T₀) hT hT' hρ₁ hρ₂ hlamA
  have := kerOmega_monoA hω₁ R hA₁ h₁ (ρ := 2 * π * (2 * ρ)) (by positivity) hT hB
  have := kerOmega_monoA hω₂ R hA₂ h₂ (ρ := 2 * π * (2 * ρ)) (by positivity) hT hB
  have := epsU_monoA (ω := ω₁) hA₁ h₁ hlam T₁
  have := epsU_monoA (ω := ω₂) hA₂ h₂ hlam T₁
  have := kerL1_nonneg
  have := kerOmega_nonneg' hω₁ R hA₁ (ρ := 2 * π * (2 * ρ)) (by positivity) hT hB
  have := kerOmega_nonneg' hω₂ R hA₂ (ρ := 2 * π * (2 * ρ)) (by positivity) hT hB
  have : 0 ≤ symM R A₁' A₂' (2 * π * (2 * ρ)) := by
    have := volB_nonneg R; have := hA₁.trans h₁; have := hA₂.trans h₂
    unfold symM; positivity
  unfold finalBoundSmooth ballHab
  gcongr

/-! ## The real form of the bound -/

/-- `finalBoundSmooth` with real entries (`K = energyK c₁ C₁ c₂ C₂`, data term `D`). -/
def finalBoundSmoothR (K R A₁ A₂ : ℝ) (ω₁ ω₂ : ℝ → ℝ) (T T₀ T' ρ₁ ρ₂ lamA ρ lam T₁ D : ℝ) : ℝ :=
  √((Real.exp K * K) ^ 2 * (volume (closedBall (0 : R3) R)).toReal) *
      √(((2 * π) ^ 3)⁻¹ * (4 * π / 3 * (2 * π * (2 * ρ)) ^ 3 *
        (symM R A₁ A₂ (2 * π * (2 * ρ)) * (stabRate K A₁ A₂ ω₁ ω₂ T T₀ T' ρ₁ ρ₂ lamA + D) +
          symM R A₁ A₂ (2 * π * (2 * ρ)) *
            (kerOmega K R A₁ ω₁ (2 * π * (2 * ρ)) T + kerOmega K R A₂ ω₂ (2 * π * (2 * ρ)) T)))) +
    Real.exp K * K * kerL1 * (epsU A₁ ω₁ lam T₁ + epsU A₂ ω₂ lam T₁) +
    3 * (√(2 * (Real.exp K * (K + 1)) ^ 2 * (A₁ + A₂)) *
      √(3 * (2 * (ω₁ (4 / (2 * π * ρ)) ^ 2 + ω₂ (4 / (2 * π * ρ)) ^ 2)))) +
    √(((2 * π * ρ) ^ 2)⁻¹ * (2 * (Real.exp K * (K + 1)) ^ 2 * (A₁ + A₂))) * √(lam * (A₁ + A₂)) +
    Real.exp K * K * (epsU A₁ ω₁ lam T₁ + epsU A₂ ω₂ lam T₁)

theorem ofReal_sqrt' {x : ℝ} (hx : 0 ≤ x) : ENNReal.ofReal √x = ENNReal.ofReal x ^ (1 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hx (by norm_num)]

theorem finalBoundSmooth_eq_ofReal {c₁ C₁ c₂ C₂ R A₁ A₂ : ℝ} {T T₀ T' ρ₁ ρ₂ lamA ρ lam T₁ D : ℝ}
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hρ : 0 < ρ) (hlam : 0 ≤ lam) (hD : 0 ≤ D)
    (hst : 0 ≤ stabRate (energyK c₁ C₁ c₂ C₂) A₁ A₂ ω₁ ω₂ T T₀ T' ρ₁ ρ₂ lamA)
    (hk₁ : 0 ≤ kerOmega (energyK c₁ C₁ c₂ C₂) R A₁ ω₁ (2 * π * (2 * ρ)) T)
    (hk₂ : 0 ≤ kerOmega (energyK c₁ C₁ c₂ C₂) R A₂ ω₂ (2 * π * (2 * ρ)) T)
    (hsy : 0 ≤ symM R A₁ A₂ (2 * π * (2 * ρ)))
    (he₁ : 0 ≤ epsU A₁ ω₁ lam T₁) (he₂ : 0 ≤ epsU A₂ ω₂ lam T₁) :
    finalBoundSmooth c₁ C₁ c₂ C₂ R A₁ A₂ ω₁ ω₂ T T₀ T' ρ₁ ρ₂ lamA ρ lam T₁ (ENNReal.ofReal D) =
      ENNReal.ofReal (finalBoundSmoothR (energyK c₁ C₁ c₂ C₂) R A₁ A₂ ω₁ ω₂
        T T₀ T' ρ₁ ρ₂ lamA ρ lam T₁ D) := by
  have hK := energyK_nonneg c₁ C₁ c₂ C₂
  have := kerL1_nonneg
  have hvol : volume (closedBall (0 : R3) R) =
      ENNReal.ofReal (volume (closedBall (0 : R3) R)).toReal :=
    (ENNReal.ofReal_toReal measure_closedBall_lt_top.ne).symm
  unfold finalBoundSmooth ballHab finalBoundSmoothR
  conv_lhs => rw [hvol]
  simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul, ofReal_sqrt',
    ENNReal.ofReal_inv_of_pos, ENNReal.ofReal_ofNat]


end Mono


end MathlibExt.Analysis.Scattering.W12StabLogRate3D
