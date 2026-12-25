/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12StabFinalSmooth3D

/-!
# A log rate, explicit exponent, for `W^{1,2}` Calderón stability with an order-`s` modulus (SB6e)

The class is `W^{1,2}` with an `L²` translation modulus of order `s` on `∇ log γ` (roughly
`log γ ∈ B^{1+s}_{2,∞}`), not bare `W^{1,2}`. The exponent is explicit, the constants `C₀, δ₀` are
existential. The bound is on `‖∇(log γ₁ − log γ₂)‖₂²` (up to `1/4`), not on `‖γ₁ − γ₂‖`, and the
data are the weak Dirichlet-to-Neumann maps on a cube containing `supp(γ_j − 1)`.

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
      rw [Real.sqrt_mul (le_max_right _ _), Real.sqrt_eq_rpow (T ^ e), ← Real.rpow_mul hT.le]
      ring_nf

theorem Pw.inv_rpow {a : ℝ} : Pw (-a) fun T => (T ^ a)⁻¹ :=
  (pw_rpow (-a)).congr (by
    filter_upwards [eventually_gt_atTop 0] with T hT; rw [Real.rpow_neg hT.le])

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

/-! ## More power-law tools -/

theorem Pw.pow {e : ℝ} {f : ℝ → ℝ} (hf : Pw e f) (n : ℕ) : Pw (n * e) (fun T => f T ^ n) := by
  induction n with
  | zero => simpa using pw_const 1
  | succ n ih => simpa [pow_succ, add_mul] using ih.mul hf

theorem Pw.of_le {e : ℝ} {f g : ℝ → ℝ} (hg : Pw e g) (h : ∀ᶠ T in atTop, |f T| ≤ g T) :
    Pw e f := by
  refine (IsBigO.of_bound 1 ?_).trans hg
  filter_upwards [h] with T hT
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact hT.trans (le_abs_self _)

/-- The modulus `ω(t) = M t^s` (`t ≥ 0`). -/
def omegaS (M s : ℝ) (t : ℝ) : ℝ := M * max t 0 ^ s

theorem omegaS_nonneg {M s : ℝ} (hM : 0 ≤ M) (t : ℝ) : 0 ≤ omegaS M s t := by
  unfold omegaS; exact mul_nonneg hM (Real.rpow_nonneg (le_max_right _ _) _)

theorem omegaS_mono {M s : ℝ} (hM : 0 ≤ M) (hs : 0 ≤ s) : Monotone (omegaS M s) := by
  intro x y hxy
  unfold omegaS
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (le_max_right _ _) (max_le_max_right 0 hxy) hs) hM

theorem omegaS_norm {M s : ℝ} (z : R3) : omegaS M s ‖z‖ = M * ‖z‖ ^ s := by
  unfold omegaS; rw [max_eq_left (norm_nonneg _)]

/-- `ω(c T^{-x}) = M c^s T^{-xs}`. -/
theorem pw_omegaS {M s : ℝ} (c x : ℝ) (hc : 0 ≤ c) {g : ℝ → ℝ}
    (hg : ∀ᶠ T in atTop, g T = c / T ^ x) : Pw (-(x * s)) (fun T => omegaS M s (g T)) := by
  refine ((pw_rpow (-(x * s))).const_mul (M * c ^ s)).congr ?_
  filter_upwards [hg, eventually_gt_atTop 0] with T h hT
  have hTx : 0 < T ^ x := Real.rpow_pos_of_pos hT x
  rw [h, omegaS, max_eq_left (div_nonneg hc hTx.le), Real.div_rpow hc hTx.le, ← Real.rpow_mul hT.le,
    Real.rpow_neg hT.le]
  ring

theorem pw_omegaS_inv {M s : ℝ} : Pw (-s) (fun T => omegaS M s T⁻¹) := by
  have := pw_omegaS (M := M) (s := s) 1 1 zero_le_one (g := fun T => T⁻¹)
    (Eventually.of_forall fun T => by rw [Real.rpow_one, one_div])
  simpa using this

theorem pw_omegaS_inv_rpow {M s : ℝ} (x : ℝ) :
    Pw (-(x * s)) (fun T => omegaS M s (T ^ x)⁻¹) :=
  pw_omegaS 1 x zero_le_one (Eventually.of_forall fun T => by rw [one_div])

theorem eventually_one_le_rpow {x : ℝ} (hx : 0 ≤ x) : ∀ᶠ T : ℝ in atTop, 1 ≤ T ^ x := by
  filter_upwards [eventually_ge_atTop 1] with T hT using Real.one_le_rpow hT hx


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

theorem kerOmega_monoA (hω0 : ∀ t, 0 ≤ ω t) (R : ℝ) {A A' : ℝ} (h : A ≤ A')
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
    dataOmega B A₁ A₂ ω₁ ω₂ T L δ N₁ N₂ I ρ₁ ρ₂ ≤
      dataOmega B A₁' A₂' ω₁ ω₂ T L δ N₁ N₂ I ρ₁ ρ₂ := by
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
  have := kerOmega_monoA hω₁ R h₁ (ρ := 2 * π * (2 * ρ)) (by positivity) hT hB
  have := kerOmega_monoA hω₂ R h₂ (ρ := 2 * π * (2 * ρ)) (by positivity) hT hB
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


/-! ## Every term decays like a power of `T` under the schedule -/

section Decay

variable {B A M s : ℝ}

theorem pw_gL2 : Pw (-(2 * s)) (fun T => gL2 B (omegaS M s) T) := by
  have := (pw_omegaS_inv (M := M) (s := s)).pow_two.const_mul
    (2 * ((B * molKap) ^ 2 * (18 * Real.exp (4 * B)) ^ 2 + 1))
  refine (this.congr (Eventually.of_forall fun T => by simp only [gL2])).mono (by linarith)

theorem pw_vgMass (hB : 0 ≤ B) (hA : 0 ≤ A) (hM : 0 ≤ M) (hs : 0 ≤ s) {u : ℝ → ℝ}
    (hu : ∀ᶠ T in atTop, 1 ≤ u T) : Pw 0 (fun T => vgMass B A (omegaS M s) (u T)) := by
  refine pw_zero_of_bound (3 * (18 * B * molKap * Real.exp (4 * B) + 2) * √A * M + 3 * A) ?_
  filter_upwards [hu] with T hT
  have := molKap_nonneg
  have h0 := vgMass_nonneg B A (omegaS M s) hA hB (omegaS_nonneg hM) (u T)
  rw [abs_of_nonneg h0]
  have hw : omegaS M s (u T)⁻¹ ≤ M := by
    unfold omegaS
    have h1 : max (u T)⁻¹ 0 ≤ 1 := max_le (inv_le_one_of_one_le₀ hT) zero_le_one
    calc M * max (u T)⁻¹ 0 ^ s ≤ M * 1 := by
          gcongr; exact Real.rpow_le_one (le_max_right _ _) h1 hs
      _ = M := mul_one M
  unfold vgMass; gcongr

theorem pw_gamOmega (hB : 0 ≤ B) (hA : 0 ≤ A) (hM : 0 ≤ M) (hs : 0 < s) (hs1 : s ≤ 1) :
    Pw (-(s / 3)) (fun T => gamOmega B A (omegaS M s) T (T ^ (1 / 2 : ℝ)) (T ^ (1 / 3 : ℝ))) := by
  have hv := pw_vgMass (u := fun T => T) hB hA hM hs.le (eventually_ge_atTop 1)
  have t1 := ((Pw.inv.mul hv.pow_two).mul ((pw_rpow (1 / 3 : ℝ)).pow_two)).mul_const
    ballJ.toReal
  have t2 := (hv.const_mul ((2 * π) ^ 3)).mul (Pw.inv_rpow (a := (1 / 3 : ℝ)))
  have t3 := (pw_gL2 (B := B) (M := M) (s := s)).const_mul ((2 * π) ^ 3)
  have t4 := ((pw_rpow (1 / 2 : ℝ)).mul Pw.inv).mul_const ((2 * π) ^ 3 * A)
  have t5 := ((pw_omegaS (M := M) (s := s) 4 (1 / 2) (by norm_num)
    (g := fun T => 4 / T ^ (1 / 2 : ℝ))
    (Eventually.of_forall fun T => rfl)).pow_two).const_mul ((2 * π) ^ 3)
  have := ((t1.add' t2 (e := -(s / 3)) (by linarith) (by linarith)).const_mul 2).add'
    (((t3.add' (t4.add' (t5.const_mul 3) (e := -(s / 3)) (by linarith) (by linarith))
      (e := -(s / 3)) (by linarith) le_rfl).const_mul 3).const_mul 12) le_rfl le_rfl
  refine this.congr (Eventually.of_forall fun T => ?_)
  simp only [gamOmega]; ring

theorem pw_vbOmega (hs : 0 < s) (hs1 : s ≤ 1) :
    Pw (-(s / 3)) (fun T => vbOmega B A (omegaS M s) T (T ^ (1 / 6 : ℝ))) := by
  have t1 := (pw_omegaS_inv (M := M) (s := s)).pow_two
  have t2 := (pw_omegaS_inv_rpow (M := M) (s := s) (1 / 6 : ℝ)).pow_two
  have t3 := (((pw_rpow (1 / 6 : ℝ)).pow 3).mul_const ((∫ y : R3, molKer 1 y ^ 2) * A ^ 2)).mul
    Pw.inv
  have := ((t1.add' t2 (e := -(s / 3)) (by linarith) (by linarith)).const_mul
    (12 * Real.exp (4 * B))).add' (t3.const_mul (18 * Real.exp (4 * B) ^ 2)) le_rfl
    (by push_cast; linarith)
  refine this.congr (Eventually.of_forall fun T => ?_)
  simp only [vbOmega]; ring

theorem pw_srcOmega (hB : 0 ≤ B) (hA : 0 ≤ A) (hM : 0 ≤ M) (hs : 0 < s) (hs1 : s ≤ 1) :
    Pw (-(s / 3)) (fun T => srcOmega B A (omegaS M s) T (T ^ (1 / 2 : ℝ)) (T ^ (1 / 3 : ℝ))) := by
  have t1 := (pw_gamOmega hB hA hM hs hs1).const_mul 2
  have t2 := ((pw_omegaS_inv (M := M) (s := s)).pow_two.const_mul
    (81 * (2 * Real.exp (4 * B)) ^ 2)).const_mul (288 * (2 * π) ^ 3)
  have := (t1.add' t2 le_rfl (by linarith)).const_mul (248832 / π)
  exact this.congr (Eventually.of_forall fun T => by simp only [srcOmega])

theorem pw_kRateExplicit (hB : 0 ≤ B) (hA : 0 ≤ A) (hM : 0 ≤ M) (hs : 0 < s) (hs1 : s ≤ 1) :
    Pw (-(s / 3)) (fun T => kRateExplicit B A A (omegaS M s) (omegaS M s) T (T ^ (1 / 6 : ℝ))
      (T ^ (1 / 2 : ℝ)) (T ^ (1 / 3 : ℝ))) := by
  have hg := pw_gamOmega hB hA hM hs hs1
  have hw := (pw_omegaS_inv (M := M) (s := s)).pow_two
  have hvb := pw_vbOmega (B := B) (A := A) (M := M) hs hs1
  have u : Pw (-(s / 3)) (fun T => C₁ (molRad B) * 8 * (81 * (2 * Real.exp (4 * B)) ^ 2 *
      omegaS M s T⁻¹ ^ 2) + C₂ (molRad B) * 2 * gamOmega B A (omegaS M s) T (T ^ (1 / 2 : ℝ))
        (T ^ (1 / 3 : ℝ))) :=
    ((hw.const_mul (81 * (2 * Real.exp (4 * B)) ^ 2)).const_mul (C₁ (molRad B) * 8)).add'
      (hg.const_mul (C₂ (molRad B) * 2)) (by linarith) le_rfl
  have := ((((u.const_mul 3).add (u.const_mul 3)).mul_const (molDelta B)⁻¹).add
    (((hvb.add hvb).const_mul (2 * ballE (molRad B) / (8 * π ^ 3))).const_mul 4 |>.mul_const
      (molDelta' B)⁻¹)).max_zero
  refine this.congr (Eventually.of_forall fun T => ?_)
  simp only [kRateExplicit, div_eq_mul_inv]

theorem pw_dVOmega {S : ℝ → ℝ} (x : ℝ) (hS : ∀ᶠ T in atTop, S T = T ^ x) :
    Pw (-(x * s)) (fun T => dVOmega B A A (omegaS M s) (omegaS M s) (S T)) := by
  have h := pw_omegaS (M := M) (s := s) 1 x zero_le_one (g := fun T => (S T)⁻¹)
    (by filter_upwards [hS] with T hT; rw [hT, one_div])
  have := ((h.const_mul √A).add (h.const_mul √A)).const_mul
    (3 * (18 * B * molKap * Real.exp (4 * B) + 2))
  exact this.congr (Eventually.of_forall fun T => by simp only [dVOmega])

theorem pw_cstR (hB : 0 ≤ B) (hA : 0 ≤ A) (hM : 0 ≤ M) (hs : 0 < s) :
    Pw (2 * (s / 24)) (fun T => cstR B A A (omegaS M s) (omegaS M s) (T ^ (s / 24))) := by
  have hb : 0 ≤ s / 24 := by positivity
  have hv := pw_vgMass hB hA hM hs.le (eventually_one_le_rpow hb)
  have hp : Pw 0 (fun T => phiMass B A A (omegaS M s) (omegaS M s) (T ^ (s / 24))) :=
    (hv.add hv).congr (Eventually.of_forall fun T => by simp only [phiMass])
  have hvm : Pw (2 * (s / 24)) (fun T => vMax B (T ^ (s / 24))) := by
    have := ((pw_rpow (s / 24)).pow_two).const_mul (3 * Real.exp (4 * B) * (B * molKap) ^ 2)
    exact (this.congr (Eventually.of_forall fun T => by simp only [vMax]; ring)).mono
      (by linarith)
  have := ((pw_const (2 * ((2 * π) ^ 3 * (6 * Real.exp (8 * B) * (A + A))))).add'
    (((hp.pow_two.mul_const ballJ2.toReal).add' (((hvm.const_mul 2).mul hp).const_mul ((2 * π) ^ 3))
      (e := 2 * (s / 24)) (by linarith) (by linarith)).const_mul 2) (by linarith) le_rfl)
  exact this.congr (Eventually.of_forall fun T => by simp only [cstR])

/-- `stabRate` under the schedule. -/
theorem pw_stabRate (hB : 0 ≤ B) (hA : 0 ≤ A) (hM : 0 ≤ M) (hs : 0 < s) (hs1 : s ≤ 1) :
    Pw (-(s ^ 2 / 24)) (fun T => stabRate B A A (omegaS M s) (omegaS M s) T (T ^ (s / 24))
      (T ^ (1 / 6 : ℝ)) (T ^ (1 / 2 : ℝ)) (T ^ (1 / 3 : ℝ)) (T ^ (s / 6 - 1))) := by
  have hs2 : s ^ 2 ≤ s := by nlinarith
  have hsrc := (pw_srcOmega hB hA hM hs hs1).const_mul ((2 * π) ^ 3)⁻¹
  have hvb := (pw_vbOmega (B := B) (A := A) (M := M) hs hs1).const_mul 2
  have h1 := ((((hsrc.add hsrc).add (hsrc.add hsrc)).add hvb).add hvb).const_mul (2 * molC B)
  have hdT := pw_dVOmega (B := B) (A := A) (M := M) (s := s) (S := fun T => T) 1
    (Eventually.of_forall fun T => (Real.rpow_one T).symm)
  have hdT0 := pw_dVOmega (B := B) (A := A) (M := M) (s := s) (S := fun T => T ^ (s / 24)) (s / 24)
    (Eventually.of_forall fun T => rfl)
  have h2 := (hdT.add' hdT0 (e := -(s ^ 2 / 24)) (by nlinarith) (by nlinarith)).const_mul 2
  have h3 := (pw_rpow (s / 6 - 1)).mul (pw_id.mul (pw_kRateExplicit hB hA hM hs hs1))
  have h4 := (Pw.inv_rpow (a := s / 6 - 1)).mul (Pw.inv.const_mul (3 / (4 * π)) |>.mul
    (pw_cstR hB hA hM hs))
  have := ((h1.add' h2 (by nlinarith) le_rfl).add' h3 le_rfl (by nlinarith)).add' h4 le_rfl
    (by nlinarith)
  refine this.congr (Eventually.of_forall fun T => ?_)
  simp only [stabRate]; ring

theorem pw_rho (a : ℝ) : Pw a (fun T => 2 * π * (2 * T ^ a)) :=
  ((pw_rpow a).const_mul (2 * π * 2)).congr (Eventually.of_forall fun T => by ring)

theorem pw_kerOmega (R : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) :
    Pw (-(s / 2)) (fun T => kerOmega B R A (omegaS M s) (2 * π * (2 * T ^ (s ^ 2 / 192))) T) := by
  have hs2 : s ^ 2 ≤ s := by nlinarith
  have ha0 : 0 ≤ s ^ 2 / 192 := by positivity
  have hρ := pw_rho (s ^ 2 / 192)
  have hw := pw_omegaS_inv (M := M) (s := s)
  have er := ((hw.const_mul (18 * Real.exp (4 * B))).mul Pw.inv).const_mul √(volB R)
  have eG := ((pw_gL2 (B := B) (M := M) (s := s)).sqrt.const_mul √(volB R)).const_mul 3
  have eV := hw.const_mul (3 * (18 * B * molKap * Real.exp (4 * B) + 2) * √A)
  have sl : Pw (s ^ 2 / 192) (fun T => 3 * (√(volB R) * √A) +
      2 * π * (2 * T ^ (s ^ 2 / 192)) * (|R| + 1) * (3 * (√(volB R) * √A)) + (|R| + 1) * (3 * A)) :=
    ((pw_const _).add' ((hρ.mul_const (|R| + 1)).mul_const (3 * (√(volB R) * √A)))
      ha0 (by simp)).add' (pw_const _) le_rfl ha0
  have k1 := (hρ.pow_two.mul_const (1 / 2)).mul er
  have k2 := hρ.mul eG
  have k4 := (hρ.pow_two.mul Pw.inv).mul sl
  have := ((k1.add' k2 (e := -(s / 2)) (by nlinarith) (by nlinarith)).add' eV le_rfl
    (by linarith)).add' k4 le_rfl (by nlinarith)
  refine this.congr (Eventually.of_forall fun T => ?_)
  simp only [kerOmega, kerErr, symLip]; ring

theorem pw_symM (R : ℝ) (hs : 0 < s) :
    Pw (s ^ 2 / 192) (fun T => symM R A A (2 * π * (2 * T ^ (s ^ 2 / 192)))) := by
  have := (pw_const (3 * A + 3 * A)).add' ((pw_rho (s ^ 2 / 192)).mul_const
    (3 * (√(volB R) * √A) + 3 * (√(volB R) * √A))) (e := s ^ 2 / 192) (by positivity) le_rfl
  exact this.congr (Eventually.of_forall fun T => by simp only [symM])

theorem pw_epsU (hs : 0 < s) (hs1 : s ≤ 1) :
    Pw (-(s ^ 3 / 576))
      (fun T => epsU A (omegaS M s) (T ^ (s ^ 2 / 192)) (T ^ (s ^ 2 / 1152))) := by
  have hs3 : s ^ 3 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
  have hh : 0 ≤ s ^ 2 / 1152 := by positivity
  have hme : ∀ᶠ T in atTop, molEps (T ^ (s ^ 2 / 1152)) = 1 / T ^ (s ^ 2 / 1152) := by
    filter_upwards [eventually_one_le_rpow hh] with T hT
    rw [molEps, max_eq_left hT, one_div]
  have hw := (pw_omegaS (M := M) (s := s) 1 (s ^ 2 / 1152) zero_le_one hme).pow_two
  have hi : Pw (3 * (s ^ 2 / 1152)) (fun T => (molEps (T ^ (s ^ 2 / 1152)))⁻¹ ^ 3) := by
    refine ((pw_rpow (s ^ 2 / 1152)).pow 3).congr ?_ |>.mono (by push_cast; linarith)
    filter_upwards [hme] with T hT; rw [hT, one_div, inv_inv]
  have t2 := ((hi.mul_const ((∫ y, molKer 1 y ^ 2) * A ^ 2)).mul
    (Pw.inv_rpow (a := s ^ 2 / 192))).mul_const 2
  have := ((hw.const_mul 2).add' (t2.const_mul 2) (e := -(s ^ 3 / 576)) (by nlinarith)
    (by nlinarith)).const_mul 2
  refine this.congr (Eventually.of_forall fun T => ?_)
  simp only [epsU]; field_simp


theorem pw_cutN (hB : 0 ≤ B) : Pw 1 (fun T => cutN B T) := by
  have := mul_nonneg hB molKap_nonneg
  have h : Pw 1 (fun T => max 1 (B * molKap * T)) :=
    (pw_id.const_mul (1 + B * molKap)).of_le (by
      filter_upwards [eventually_ge_atTop 1] with T hT
      rw [abs_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
      refine max_le (by nlinarith) (by nlinarith))
  exact (h.const_mul (Real.exp B)).congr (Eventually.of_forall fun T => by simp only [cutN])

/-- The `δ`-weighted jet factor of the data term, `δ = e^{-12LT}`: it decays faster than every
power of `T`. -/
theorem pw_jet (hB : 0 ≤ B) {L : ℝ} (hL : 0 < L) (e : ℝ) :
    Pw e (fun T => Real.exp (-(12 * L * T)) *
      (jetC (2 * T) (cutN B T) L ^ 2 + jetC (2 * T) (cutN B T) L ^ 2)) := by
  have hN := ((pw_cutN hB).const_mul 4).pow_two.const_mul 2
  have := Pw.exp_mul (b := 6 * L) (by positivity) hN e
  refine this.congr ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  have hx : Real.exp (-(6 * L * T)) = Real.exp (-(12 * L * T)) *
      Real.exp (|2 * T| * (3 * L / 2)) * Real.exp (|2 * T| * (3 * L / 2)) := by
    rw [← Real.exp_add, ← Real.exp_add, abs_of_nonneg (by linarith)]; ring_nf
  rw [hx]; simp only [jetC]; ring

theorem pw_gamOmegaV (hB : 0 ≤ B) (hA : 0 ≤ A) (hM : 0 ≤ M) (hs : 0 < s) :
    Pw 1 (fun T => gamOmegaV B A (omegaS M s) T (T ^ (1 / 2 : ℝ)) (T ^ (1 / 3 : ℝ))) := by
  have hv := pw_vgMass (u := fun T => T) hB hA hM hs.le (eventually_ge_atTop 1)
  have hvm : Pw 2 (fun T => vMax B T) := by
    have := (pw_id.pow_two).const_mul (3 * Real.exp (4 * B) * (B * molKap) ^ 2)
    exact (this.congr (Eventually.of_forall fun T => by simp only [vMax]; ring)).mono
      (by norm_num)
  have t1 := ((Pw.inv.mul hv.pow_two).mul ((pw_rpow (1 / 3 : ℝ)).pow_two)).mul_const
    ballJ.toReal
  have t2 := (Pw.inv.mul (Pw.inv_rpow (a := (1 / 3 : ℝ)))).mul
    ((hvm.mul hv).const_mul ((2 * π) ^ 3))
  have t3 := (pw_gL2 (B := B) (M := M) (s := s)).const_mul ((2 * π) ^ 3)
  have t4 := ((pw_rpow (1 / 2 : ℝ)).mul Pw.inv).mul_const ((2 * π) ^ 3 * A)
  have t5 := ((pw_omegaS (M := M) (s := s) 4 (1 / 2) (by norm_num)
    (g := fun T => 4 / T ^ (1 / 2 : ℝ))
    (Eventually.of_forall fun T => rfl)).pow_two).const_mul ((2 * π) ^ 3)
  have := ((t1.add' t2 (e := 1) (by norm_num) (by norm_num)).const_mul 2).add'
    (((t3.add' (t4.add' (t5.const_mul 3) (e := 1) (by norm_num) (by nlinarith))
      (e := 1) (by linarith) le_rfl).const_mul 3).const_mul 12) le_rfl le_rfl
  refine this.congr (Eventually.of_forall fun T => ?_)
  simp only [gamOmegaV]; ring

theorem pw_srcOmegaV (hB : 0 ≤ B) (hA : 0 ≤ A) (hM : 0 ≤ M) (hs : 0 < s) :
    Pw 1 (fun T => srcOmegaV B A (omegaS M s) T (T ^ (1 / 2 : ℝ)) (T ^ (1 / 3 : ℝ))) := by
  have t1 := (pw_gamOmegaV hB hA hM hs).const_mul 2
  have t2 := ((pw_omegaS_inv (M := M) (s := s)).pow_two.const_mul
    (81 * (2 * Real.exp (4 * B)) ^ 2)).const_mul (288 * (2 * π) ^ 3)
  have := (t1.add' t2 le_rfl (by linarith)).const_mul (248832 / π)
  exact this.congr (Eventually.of_forall fun T => by simp only [srcOmegaV])

/-- The data term of the schedule (`δ = e^{-12LT}`). -/
def dataT (B A M s L : ℝ) (T : ℝ) : ℝ :=
  dataOmega B A A (omegaS M s) (omegaS M s) T L (Real.exp (-(12 * L * T))) (cutN B T) (cutN B T)
    (36 * π * L ^ 3) (T ^ (1 / 2 : ℝ)) (T ^ (1 / 3 : ℝ))

theorem pw_dataT (hB : 0 ≤ B) (hA : 0 ≤ A) (hM : 0 ≤ M) (hs : 0 < s) {L : ℝ}
    (hL : 0 < L) : Pw (-1) (fun T => dataT B A M s L T) := by
  have hJ := pw_jet hB hL (-10)
  have hP1 : Pw 1 (fun T : ℝ => 4 + 12 * T) :=
    (pw_const 4).add' (pw_id.const_mul 12) (by norm_num) le_rfl
  have hPA : Pw 2 (fun T : ℝ => 4 * (((4 + 12 * T) ^ 2 + 108 * T ^ 2) * L ^ 3)) :=
    (((hP1.pow_two.add' (pw_id.pow_two.const_mul 108) (e := 2) (by norm_num)
      (by norm_num)).mul_const
      (L ^ 3)).const_mul 4).congr (Eventually.of_forall fun T => rfl) |>.mono (by norm_num)
  have hlow : Pw (1 / 2) (fun T : ℝ => √(lowB (2 * T) 4 * (36 * π * L ^ 3))) := by
    have := (pw_id.const_mul (2 * ballE 4 / (8 * π ^ 3) * (36 * π * L ^ 3))).sqrt
    exact this.congr (Eventually.of_forall fun T => by simp only [lowB]; ring_nf)
  have haB : Pw (1 / 2) (fun T => aBar T (36 * π * L ^ 3)) :=
    (hlow.add' (Pw.inv.const_mul (√2 / 4)) le_rfl (by norm_num)).congr
      (Eventually.of_forall fun T => by simp only [aBar]; ring)
  have hbB : Pw (3 / 2) (fun T => bBar T (36 * π * L ^ 3)) :=
    (((pw_id.const_mul 8).mul hlow).add' (pw_const √2) (by norm_num) (by norm_num)).congr
      (Eventually.of_forall fun T => by simp only [bBar]; ring)
  have hPB : Pw 3 (fun T => 2 * (((4 + 12 * T) ^ 2 * aBar T (36 * π * L ^ 3) ^ 2 +
      3 * bBar T (36 * π * L ^ 3) ^ 2) * (2 * molC B) ^ 2)) :=
    ((((hP1.pow_two.mul haB.pow_two).add' (hbB.pow_two.const_mul 3) (by norm_num)
      (by norm_num)).mul_const
      ((2 * molC B) ^ 2)).const_mul 2)
  have hsrc := pw_srcOmegaV hB hA hM hs |>.const_mul ((2 * π) ^ 3)⁻¹
  have := (hJ.mul hPA).add' ((hJ.mul hPB).mul (hsrc.add hsrc)) (e := -1) (by norm_num) (by norm_num)
  refine this.congr (Eventually.of_forall fun T => ?_)
  simp only [dataT, dataOmega, dataCoefA, dataCoefB]


/-- The real bound along the schedule. -/
def rateF (B R A M s L : ℝ) (T : ℝ) : ℝ :=
  finalBoundSmoothR B R A A (omegaS M s) (omegaS M s) T (T ^ (s / 24)) (T ^ (1 / 6 : ℝ))
    (T ^ (1 / 2 : ℝ)) (T ^ (1 / 3 : ℝ)) (T ^ (s / 6 - 1)) (T ^ (s ^ 2 / 192)) (T ^ (s ^ 2 / 192))
    (T ^ (s ^ 2 / 1152)) (dataT B A M s L T)

/-- **The whole bound decays like `T^{-s³/576}`.** -/
theorem pw_rateF (R : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hM : 0 ≤ M) (hs : 0 < s) (hs1 : s ≤ 1)
    {L : ℝ} (hL : 0 < L) : Pw (-(s ^ 3 / 576)) (fun T => rateF B R A M s L T) := by
  have hs2 : s ^ 2 ≤ s := by nlinarith
  have hs3 : s ^ 3 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
  have hs2' : 0 ≤ s ^ 2 := sq_nonneg s
  have hs3' : 0 ≤ s ^ 3 := by positivity
  have hst := pw_stabRate (B := B) (A := A) hB hA hM hs hs1
  have hD := pw_dataT (L := L) hB hA hM hs hL
  have hk := pw_kerOmega (B := B) (A := A) (M := M) R hs hs1
  have hsy := pw_symM (A := A) R hs
  have hball := ((((pw_rho (s ^ 2 / 192)).pow 3).const_mul (4 * π / 3)).mul
    ((hsy.mul (hst.add' hD le_rfl (by nlinarith))).add (hsy.mul (hk.add' hk (e := -(s ^ 2 / 24))
      (by nlinarith) (by nlinarith))))).const_mul ((2 * π) ^ 3)⁻¹
  have t1 := ((pw_const ((Real.exp B * B) ^ 2 * (volume (closedBall (0 : R3) R)).toReal)).sqrt).mul
    hball.sqrt
  have he := pw_epsU (A := A) (M := M) hs hs1
  have t2 := (he.add he).const_mul (Real.exp B * B * kerL1)
  have hw := (pw_omegaS (M := M) (s := s) (4 / (2 * π)) (s ^ 2 / 192) (by positivity)
    (g := fun T => 4 / (2 * π * T ^ (s ^ 2 / 192))) (Eventually.of_forall fun T => by ring)).pow_two
  have t3 := (((pw_const (2 * (Real.exp B * (B + 1)) ^ 2 * (A + A))).sqrt).mul
    (((hw.add hw).const_mul 2).const_mul 3).sqrt).const_mul 3
  have hinv : Pw (-(s ^ 2 / 192) + -(s ^ 2 / 192))
      (fun T => ((2 * π * T ^ (s ^ 2 / 192)) ^ 2)⁻¹) :=
    (((Pw.inv_rpow (a := s ^ 2 / 192)).mul (Pw.inv_rpow (a := s ^ 2 / 192))).const_mul
      ((2 * π) ^ 2)⁻¹).congr (Eventually.of_forall fun T => by ring)
  have t4 := (hinv.mul_const (2 * (Real.exp B * (B + 1)) ^ 2 * (A + A))).sqrt.mul
    ((pw_rpow (s ^ 2 / 192)).mul_const (A + A)).sqrt
  have t5 := (he.add he).const_mul (Real.exp B * B)
  have := (((t1.add' t2 (e := -(s ^ 3 / 576)) (by push_cast; nlinarith) le_rfl).add' t3 le_rfl
    (by nlinarith)).add' t4 le_rfl (by nlinarith)).add' t5 le_rfl le_rfl
  exact this.congr (Eventually.of_forall fun T => by simp only [rateF, finalBoundSmoothR])

end Decay

/-! ## Non-negativity of the pieces -/

section Nonneg

variable {B : ℝ} {ω₁ ω₂ : ℝ → ℝ}

theorem stabRate_nonneg' (hB : 0 ≤ B) (hω₁ : ∀ t, 0 ≤ ω₁ t) (hω₂ : ∀ t, 0 ≤ ω₂ t)
    {A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    {T T₀ T' ρ₁ ρ₂ lam : ℝ} (hT : 0 ≤ T) (hT' : 0 ≤ T') (hρ₁ : 0 ≤ ρ₁)
    (hρ₂ : 0 ≤ ρ₂) (hlam : 0 ≤ lam) :
    0 ≤ stabRate B A₁ A₂ ω₁ ω₂ T T₀ T' ρ₁ ρ₂ lam := by
  have := molKap_nonneg; have := molC_nonneg' B
  have := hω₁ T⁻¹; have := hω₁ T'⁻¹; have := hω₁ (4 / ρ₁); have := hω₁ T₀⁻¹
  have := hω₂ T⁻¹; have := hω₂ T'⁻¹; have := hω₂ (4 / ρ₁); have := hω₂ T₀⁻¹
  have : 0 ≤ ∫ y : R3, molKer 1 y ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have := vMax_nonneg B T₀
  have := vgMass_nonneg B A₁ ω₁ hA₁ hB hω₁ T; have := vgMass_nonneg B A₂ ω₂ hA₂ hB hω₂ T
  have := vgMass_nonneg B A₁ ω₁ hA₁ hB hω₁ T₀; have := vgMass_nonneg B A₂ ω₂ hA₂ hB hω₂ T₀
  unfold stabRate srcOmega gamOmega vbOmega dVOmega kRateExplicit cstR phiMass gL2
  positivity

theorem symM_nonneg' (R : ℝ) {A₁ A₂ ρ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hρ : 0 ≤ ρ) :
    0 ≤ symM R A₁ A₂ ρ := by
  have := volB_nonneg R; unfold symM; positivity

end Nonneg



/-! ## The rate theorem -/

/-- The rate exponent. -/
def rateTheta (s : ℝ) : ℝ := s ^ 3 / 576

set_option maxHeartbeats 1600000 in
-- the final assembly
/-- **SB6e headline: a logarithmic rate (explicit exponent, existential constant) for `W^{1,2}`
Calderón stability with an order-`s` `L²` modulus on `∇ log γ`.**
Fix `c, C, R`, a box side `L ≥ 2(R+2)`, `Ā ≥ 0`, `M ≥ 0` and `0 < s ≤ 1`. There are `C₀` and
`δ₀ > 0`, depending only on these, such that for every two conductivities `γ₁, γ₂` with
`c ≤ γ_j ≤ C`, `γ_j = 1` off `B_R`, `γ_j ∈ W^{1,2}`, whose `a_j = ∇ log √γ_j` satisfy
`‖a_j‖₂² ≤ Ā` and `‖a_j(· − z) − a_j‖₂ ≤ M ‖z‖^s` for all `z`, and whose weak
Dirichlet-to-Neumann maps on the box are `δ`-close with `0 < δ ≤ δ₀`:
`e^{-K} ‖a₁ − a₂‖₂² ≤ C₀ (log 1/δ)^{-s³/576}` (`K = energyK c C c C`). -/
theorem stability_w12_log_rate {c C R M s Abar L : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hM : 0 ≤ M)
    (hAbar : 0 ≤ Abar) (hL : 0 < L) (hLR : 2 * (R + 2) ≤ L) :
    ∃ C₀ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (γ₁ γ₂ : R3 → ℝ) (dγ₁ dγ₂ : R3 → R3)
      (hγ₁ : HabConductivityW12 γ₁ dγ₁ c C R) (hγ₂ : HabConductivityW12 γ₂ dγ₂ c C R),
      (∫ y, ‖habA γ₁ dγ₁ y‖ ^ 2) ≤ Abar → (∫ y, ‖habA γ₂ dγ₂ y‖ ^ 2) ≤ Abar →
      (∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖habA γ₁ dγ₁ (x - z) - habA γ₁ dγ₁ x‖ ^ 2) ≤
        ENNReal.ofReal ((M * ‖z‖ ^ s) ^ 2)) →
      (∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖habA γ₂ dγ₂ (x - z) - habA γ₂ dγ₂ x‖ ^ 2) ≤
        ENNReal.ofReal ((M * ‖z‖ ^ s) ^ 2)) →
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      HasWeakDtNDistLe hL (lt_min hγ₁.pos hγ₂.pos)
        (isMeasurableAnisoElliptic_habW12 hγ₁ L (min_le_left c c) (le_max_left C C))
        (isMeasurableAnisoElliptic_habW12 hγ₂ L (min_le_right c c) (le_max_right C C)) δ →
      Real.exp (-energyK c C c C) * ∫ x, ‖dA γ₁ dγ₁ γ₂ dγ₂ x‖ ^ 2 ≤
        C₀ * Real.log (1 / δ) ^ (-rateTheta s) := by
  set B := energyK c C c C with hBdef
  have hB : 0 ≤ B := energyK_nonneg _ _ _ _
  set a : ℝ := s ^ 2 / 192 with ha
  have ha0 : 0 < a := by positivity
  have hF := pw_rateF R hB hAbar hM hs hs1 hL
  obtain ⟨K₀, hK⟩ := hF.bound
  -- the eventual side conditions of the schedule
  have hρT : ∀ᶠ T in atTop, 2 * π * (2 * T ^ a) ≤ T := by
    have h1a : 0 < 1 - a := by
      have : s ^ 2 ≤ 1 := by nlinarith
      rw [ha]; linarith
    filter_upwards [(tendsto_rpow_atTop h1a).eventually_ge_atTop (4 * π),
      eventually_gt_atTop 0] with T h hT
    calc 2 * π * (2 * T ^ a) = T ^ a * (4 * π) := by ring
      _ ≤ T ^ a * T ^ (1 - a) := by gcongr
      _ = T := by rw [← Real.rpow_add hT]; simp
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 ((hK.and hρT).and (eventually_ge_atTop 1))
  set T₃ := max T₂ 1
  refine ⟨K₀ * (12 * L) ^ rateTheta s, Real.exp (-(12 * L * T₃)), Real.exp_pos _, ?_⟩
  intro γ₁ γ₂ dγ₁ dγ₂ hγ₁ hγ₂ hA₁ hA₂ hω₁ hω₂ δ hδ hδ₀ hδd
  -- the CGO scale
  set T := Real.log (1 / δ) / (12 * L) with hTdef
  have hlogδ : Real.log δ ≤ -(12 * L * T₃) := by
    calc Real.log δ ≤ Real.log (Real.exp (-(12 * L * T₃))) := Real.log_le_log hδ hδ₀
      _ = _ := Real.log_exp _
  have hTT₃ : T₃ ≤ T := by
    rw [hTdef, le_div_iff₀ (by positivity), one_div, Real.log_inv]; linarith
  have hT₂T : T₂ ≤ T := (le_max_left _ _).trans hTT₃
  have hT1 : 1 ≤ T := (le_max_right _ _).trans hTT₃
  have hT0 : 0 < T := by linarith
  obtain ⟨⟨hKT, hρT'⟩, -⟩ := hT₂ T hT₂T
  have hδT : δ = Real.exp (-(12 * L * T)) := by
    rw [hTdef, show 12 * L * (Real.log (1 / δ) / (12 * L)) = Real.log (1 / δ) by field_simp,
      one_div, Real.log_inv, neg_neg, Real.exp_log hδ]
  -- the moduli
  have hω0 := omegaS_nonneg (s := s) hM
  have hωm := omegaS_mono (s := s) hM hs.le
  have hω₁' : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖habA γ₁ dγ₁ (x - z) - habA γ₁ dγ₁ x‖ ^ 2) ≤
      ENNReal.ofReal (omegaS M s ‖z‖ ^ 2) := fun z => by rw [omegaS_norm]; exact hω₁ z
  have hω₂' : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖habA γ₂ dγ₂ (x - z) - habA γ₂ dγ₂ x‖ ^ 2) ≤
      ENNReal.ofReal (omegaS M s ‖z‖ ^ 2) := fun z => by rw [omegaS_norm]; exact hω₂ z
  have hA₁0 : 0 ≤ ∫ y, ‖habA γ₁ dγ₁ y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hA₂0 : 0 ≤ ∫ y, ‖habA γ₂ dγ₂ y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hpos : ∀ x : ℝ, 0 < T ^ x := fun x => Real.rpow_pos_of_pos hT0 x
  -- the final explicit bound at the schedule
  have h1 := stability_w12_smooth_closed_explicit (T₁ := T ^ (s ^ 2 / 1152)) hγ₁ hγ₂ hωm hω0 hω₁'
    hωm hω0 hω₂' hL hLR hδ.le hδd (T₀ := T ^ (s / 24)) (T' := T ^ (1 / 6 : ℝ))
    (ρ₁ := T ^ (1 / 2 : ℝ)) (ρ₂ := T ^ (1 / 3 : ℝ)) (lamA := T ^ (s / 6 - 1)) (ρ := T ^ a)
    (lam := T ^ a) hT1 (Real.one_le_rpow hT1 (by positivity)) (Real.one_le_rpow hT1 (by norm_num))
    (hpos _) (hpos _) (hpos _) (hpos _) hρT' (hpos _)
  -- uniform in the class
  have h2 := h1.trans (finalBoundSmooth_monoA hω0 hω0 hA₁0 hA₂0 hA₁ hA₂ hT0.le (hpos _).le
    (hpos _).le (hpos _).le (hpos _).le (hpos _).le (hpos _).le
    (ENNReal.ofReal_le_ofReal (dataOmega_monoA hB hω0 hω0 hA₁0 hA₂0 hA₁ hA₂ hδ.le hT0.le
      (hpos _).le (hpos _).le)))
  rw [hδT] at h2
  -- the real form
  have hD0 : 0 ≤ dataT B Abar M s L T := by
    have := dataCoefA_nonneg (T := T) (N₁ := cutN B T) (N₂ := cutN B T) (Real.exp_pos
      (-(12 * L * T))).le hL.le
    have := dataCoefB_nonneg (B := B) (T := T) (L := L) (N₁ := cutN B T) (N₂ := cutN B T)
      (I := 36 * π * L ^ 3) (Real.exp_pos (-(12 * L * T))).le
    have h3 := srcOmegaV_monoA hB hω0 le_rfl hAbar (hT := hT0.le) (hρ₁ := (hpos (1 / 2)).le)
      (hρ₂ := (hpos (1 / 3)).le)
    have h4 : 0 ≤ srcOmegaV B 0 (omegaS M s) T (T ^ (1 / 2 : ℝ)) (T ^ (1 / 3 : ℝ)) := by
      have := hω0 T⁻¹; have := hω0 (4 / T ^ (1 / 2 : ℝ)); have := vMax_nonneg B T
      have := molKap_nonneg; have := gL2_nonneg' B (omegaS M s) T
      have := vgMass_nonneg B 0 (omegaS M s) le_rfl hB hω0 T
      have := hpos (1 / 2); have := hpos (1 / 3)
      unfold srcOmegaV gamOmegaV; positivity
    have h5 := h4.trans h3
    unfold dataT dataOmega; positivity
  have he := epsU_nonneg Abar hω0 (hpos a) (T ^ (s ^ 2 / 1152))
  replace h2 : ENNReal.ofReal (Real.exp (-B) * ∫ x, ‖dA γ₁ dγ₁ γ₂ dγ₂ x‖ ^ 2) ≤
      finalBoundSmooth c C c C R Abar Abar (omegaS M s) (omegaS M s) T (T ^ (s / 24))
        (T ^ (1 / 6 : ℝ)) (T ^ (1 / 2 : ℝ)) (T ^ (1 / 3 : ℝ)) (T ^ (s / 6 - 1)) (T ^ a) (T ^ a)
        (T ^ (s ^ 2 / 1152)) (ENNReal.ofReal (dataT B Abar M s L T)) := h2
  rw [finalBoundSmooth_eq_ofReal hAbar hAbar (hpos a) (hpos a).le hD0
    (stabRate_nonneg' (T₀ := T ^ (s / 24)) hB hω0 hω0 hAbar hAbar hT0.le (hpos _).le (hpos _).le
      (hpos _).le (hpos _).le)
    (kerOmega_nonneg' hω0 R hAbar (by positivity) hT0.le hB)
    (kerOmega_nonneg' hω0 R hAbar (by positivity) hT0.le hB)
    (symM_nonneg' R hAbar hAbar (by positivity)) he he] at h2
  have hF0 : 0 ≤ rateF B R Abar M s L T := by
    have := kerL1_nonneg
    unfold rateF finalBoundSmoothR; positivity
  have h3 : Real.exp (-B) * ∫ x, ‖dA γ₁ dγ₁ γ₂ dγ₂ x‖ ^ 2 ≤ rateF B R Abar M s L T :=
    (ENNReal.ofReal_le_ofReal_iff hF0).1 h2
  -- the power of `T` as a power of `log (1/δ)`
  have hlog0 : 0 ≤ Real.log (1 / δ) := by
    have := mul_pos (by norm_num : (0 : ℝ) < 12) hL
    have : 0 < T * (12 * L) := by positivity
    rw [hTdef, div_mul_cancel₀ _ (by positivity)] at this; exact this.le
  rw [Real.norm_of_nonneg hF0, Real.norm_of_nonneg (hpos _).le] at hKT
  calc Real.exp (-B) * ∫ x, ‖dA γ₁ dγ₁ γ₂ dγ₂ x‖ ^ 2 ≤ rateF B R Abar M s L T := h3
    _ ≤ K₀ * T ^ (-(s ^ 3 / 576)) := hKT
    _ = K₀ * (12 * L) ^ rateTheta s * Real.log (1 / δ) ^ (-rateTheta s) := by
      have h12 : 0 < 12 * L := by positivity
      rw [hTdef, Real.div_rpow hlog0 h12.le, Real.rpow_neg (x := 12 * L) h12.le, rateTheta,
        div_inv_eq_mul]
      ring


end MathlibExt.Analysis.Scattering.W12StabLogRate3D
