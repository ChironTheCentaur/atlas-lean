/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12UniformConstants3D
public import MathlibExt.Analysis.Scattering.W12LowPiecesHS3D

/-!
# Rates for the mollified family (RC1, PT4f-4)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, (3.5)–(3.6) and the limits in the proof of Lemma 3.2:
for `γ = e^{2h}` with `|h| ≤ B`, `h = 0` off a ball, `h ∈ L²` with weak gradient `a ∈ L²`,

* `tendsto_integral_molVb`: `‖V_b‖₁ → 0` for the tail `V_b = (V_T − T)⁺` of PT4f-3.

Status: PARTIAL (PT4f-4, being written). Not yet done: `T²‖r_T‖₂² → 0`, the source terms
`Γ_T(q_T) → 0`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12MollifiedRates3D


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

local notation "R3" => EuclideanSpace ℝ (Fin 3)

local notation "L2" => Lp ℂ 2 (volume : Measure R3)
open MathlibExt.Analysis.Scattering.W12FrameInstance3D
open MathlibExt.Analysis.Scattering.W12MollifiedGrad3D
open MathlibExt.Analysis.Scattering.W12MollifiedLimits3D
open MathlibExt.Analysis.Scattering.W12MollifiedL2Limit3D
open MathlibExt.Analysis.Scattering.W12HighCoercive3D
open MathlibExt.Analysis.Scattering.W12RefOpBound3D
open MathlibExt.Analysis.Scattering.W12ReferenceOp3D
open MathlibExt.Analysis.Scattering.W12UniformConstants3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open MathlibExt.Analysis.Scattering.W12MollifiedGrad3D
open MathlibExt.Analysis.Scattering.W12MollifiedLimits3D
open Filter Set Metric Topology

section Vb

variable {h : R3 → ℝ} {a : R3 → R3} {B R : ℝ}

/-- `(w − T)⁺ → 0` in `L¹` for integrable `w`. -/
theorem tendsto_integral_posPart_sub {w : R3 → ℝ} (hw : Integrable w) :
    Tendsto (fun T : ℝ => ∫ x, max (w x - T) 0) atTop (𝓝 0) := by
  rw [show (𝓝 (0 : ℝ)) = 𝓝 (∫ _x : R3, (0 : ℝ)) by simp]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => |w x|)
    (Eventually.of_forall fun T => ((hw.1.sub aestronglyMeasurable_const).sup
      aestronglyMeasurable_const)) ?_ hw.abs ?_
  · filter_upwards [eventually_ge_atTop 0] with T hT
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [le_abs_self (w x)]) (abs_nonneg _)
  · refine Eventually.of_forall fun x => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (w x)] with T hT
    rw [max_eq_right (by linarith)]

theorem integrable_posPart_sub {w : R3 → ℝ} (hw : Integrable w) {T : ℝ} (hT : 0 ≤ T) :
    Integrable fun x => max (w x - T) 0 := by
  refine hw.abs.mono' ((hw.1.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  rcases le_total (w x - T) 0 with h1 | h1
  · rw [max_eq_right h1]; exact abs_nonneg _
  · rw [max_eq_left h1]
    linarith [le_abs_self (w x)]

/-- **`‖V_b‖₁ → 0`**: the tail `V_b = (V_T − T)⁺` of `V_T = e^{2(h−H_T)}|∇H_T|²` vanishes in
`L¹`, since `V_T → |a|²` in `L¹` and `(|a|² − T)⁺ → 0`. -/
theorem tendsto_integral_molVb (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume) :
    Tendsto (fun T => ∫ x, molVb T h hh B x) atTop (𝓝 0) := by
  set w : R3 → ℝ := fun x => ∑ m, (inner ℝ (a x) (unitE m)) ^ 2
  have hwi : Integrable w := by
    refine integrable_finsetSum _ fun m _ => ?_
    have hm : MemLp (fun x => inner ℝ (a x) (unitE m)) 2 volume := ha.inner_const _
    simpa [sq_abs] using hm.norm.integrable_sq
  have hV := tendsto_coefV hh hB hw ha
  have hP := tendsto_integral_posPart_sub hwi
  have hsum := hV.add hP
  rw [zero_add] at hsum
  refine squeeze_zero' (Eventually.of_forall fun T => integral_nonneg fun x =>
    molVb_nonneg T hh B x) ?_ hsum
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hVi : Integrable fun x => ‖coefV (fun y => Real.exp (2 * h y)) (molChi T h) x -
      ((w x : ℝ) : ℂ)‖ := by
    refine Integrable.norm ((integrable_molV T hh hB hR).congr ?_ |>.sub
      (Complex.ofRealCLM.integrable_comp hwi))
    filter_upwards [molCoef_ae' T hh hB hR] with x ⟨_, e2, _⟩
    rw [e2]; rfl
  rw [← integral_add hVi (integrable_posPart_sub hwi (by linarith))]
  refine integral_mono_ae (integrable_molVb hT hh hB hR) (hVi.add
    (integrable_posPart_sub hwi (by linarith))) ?_
  filter_upwards [molVb_ae hT hh hB] with x hx
  rw [hx, coefV_exp T
    (hh.locallyIntegrable (by norm_num)), ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  change max (molVr T h x - T) 0 ≤ |molVr T h x - w x| + max (w x - T) 0
  rcases le_total (molVr T h x - T) 0 with h1 | h1
  · rw [max_eq_right h1]; positivity
  · rw [max_eq_left h1]
    have := le_abs_self (molVr T h x - w x)
    have := le_max_left (w x - T) 0
    linarith

end Vb


/-! ## Section 2: the `Γ` weight against a Fourier square -/

section Gamma

open MathlibExt.Analysis.Scattering.W12LowPiecesHS3D
open MathlibExt.Analysis.Scattering.W12SourceBound3D

theorem fourier_sub_int {f g : R3 → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : R3) :
    𝓕 (fun x => f x - g x) ξ = 𝓕 f ξ - 𝓕 g ξ := by
  rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_sub
    ((Real.fourierIntegral_convergent_iff ξ).2 hf) ((Real.fourierIntegral_convergent_iff ξ).2 hg)]
  simp_rw [smul_sub]

/-- Dilation: `∫ g(r x) dx = r⁻³ ∫ g`. -/
theorem lintegral_comp_smul_pos {g : R3 → ℝ≥0∞} (hg : Measurable g) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, g (r • x) = ENNReal.ofReal ((r ^ 3)⁻¹) * ∫⁻ x, g x := by
  have hm := Measure.map_addHaar_smul (volume : Measure R3) hr.ne'
  rw [← lintegral_map hg (measurable_const_smul _), hm, lintegral_smul_measure, smul_eq_mul,
    finrank_euclideanSpace, Fintype.card_fin, abs_of_pos (by positivity)]

/-- `J = ∫_{|η|<1} |η|⁻¹`. -/
def ballJ : ℝ≥0∞ := ∫⁻ η in ball (0 : R3) 1, (ENNReal.ofReal ‖η‖)⁻¹

theorem ballJ_lt_top : ballJ < ⊤ := by
  have := lintegral_ball_inv_lt_top (τ := 1) one_pos
  simpa [ballJ] using this

theorem ofReal_mul_inv_eq {s : ℝ} (t : ℝ) (hs : 0 < s) :
    (ENNReal.ofReal (s * t))⁻¹ = ENNReal.ofReal s⁻¹ * (ENNReal.ofReal t)⁻¹ := by
  rw [ENNReal.ofReal_mul hs.le, ENNReal.mul_inv (Or.inl (by simpa using hs))
    (Or.inl ENNReal.ofReal_ne_top), ENNReal.ofReal_inv_of_pos hs]

/-- **Scaling of the ball integral**: `∫_{|η|<ρ} |η|⁻¹ = ρ² J`. -/
theorem lintegral_ball_inv_scale {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ η in ball (0 : R3) ρ, (ENNReal.ofReal ‖η‖)⁻¹ = ENNReal.ofReal (ρ ^ 2) * ballJ := by
  set g : R3 → ℝ≥0∞ := (ball (0 : R3) ρ).indicator fun η => (ENNReal.ofReal ‖η‖)⁻¹ with hg
  have hgm : Measurable g := Measurable.indicator (by fun_prop) measurableSet_ball
  have hsc := lintegral_comp_smul_pos hgm hρ
  have hcomp : (fun x => g (ρ • x)) = (ball (0 : R3) 1).indicator
      fun x => ENNReal.ofReal ρ⁻¹ * (ENNReal.ofReal ‖x‖)⁻¹ := by
    funext x
    have hmem : ρ • x ∈ ball (0 : R3) ρ ↔ x ∈ ball (0 : R3) 1 := by
      simp only [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
      constructor
      · intro h; nlinarith [norm_nonneg x]
      · intro h; nlinarith [norm_nonneg x]
    by_cases hx : x ∈ ball (0 : R3) 1
    · rw [hg, indicator_of_mem (hmem.2 hx), indicator_of_mem hx, norm_smul, Real.norm_eq_abs,
        abs_of_pos hρ, ofReal_mul_inv_eq _ hρ]
    · rw [hg, indicator_of_notMem (fun h => hx (hmem.1 h)), indicator_of_notMem hx]
  rw [hcomp, lintegral_indicator measurableSet_ball,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hsc
  rw [← lintegral_indicator measurableSet_ball, ← hg]
  have hne : ENNReal.ofReal ((ρ ^ 3)⁻¹) ≠ 0 := by simpa using (by positivity : 0 < (ρ ^ 3)⁻¹)
  have key : ∫⁻ x, g x = ENNReal.ofReal (ρ ^ 3) * (ENNReal.ofReal ρ⁻¹ * ballJ) := by
    rw [ballJ, hsc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
  rw [key, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

/-- **The low/high split of `Γ_τ(|f̂|²)`** at radius `ρ`: below `ρ` use `|f̂| ≤ ‖f‖₁` and
`w ≤ (τ|η|)⁻¹`, above `ρ` use `w ≤ (τρ)⁻¹` and Plancherel. -/
theorem lintegral_wG_fourier_le {f : R3 → ℂ} (hf : Integrable f) (hf2 : MemLp f 2)
    {τ ρ : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ) :
    ∫⁻ η, wG τ η * ‖𝓕 f ((2 * π)⁻¹ • η)‖ₑ ^ 2 ≤
      ENNReal.ofReal (τ⁻¹ * (∫ x, ‖f x‖) ^ 2) * (ENNReal.ofReal (ρ ^ 2) * ballJ) +
        ENNReal.ofReal (τ * ρ)⁻¹ * (ENNReal.ofReal ((2 * π) ^ 3) * ∫⁻ x, ‖f x‖ₑ ^ 2) := by
  set M := ∫ x, ‖f x‖ with hM
  set a : R3 → ℝ≥0∞ := fun η => ‖𝓕 f ((2 * π)⁻¹ • η)‖ₑ ^ 2 with ha
  have ham : Measurable a :=
    ((continuous_fourier_of_integrable hf).comp (continuous_const_smul _)).measurable.eNorm.pow_const 2
  set ind : R3 → ℝ≥0∞ := (ball (0 : R3) ρ).indicator
    fun η => ENNReal.ofReal (τ⁻¹ * M ^ 2) * (ENNReal.ofReal ‖η‖)⁻¹ with hind
  have hindm : Measurable ind := Measurable.indicator (by fun_prop) measurableSet_ball
  have pt : ∀ η, wG τ η * a η ≤ ind η + ENNReal.ofReal (τ * ρ)⁻¹ * a η := by
    intro η
    by_cases hη : η ∈ ball (0 : R3) ρ
    · rw [hind, indicator_of_mem hη]
      refine le_add_right ?_
      have h1 : wG τ η ≤ ENNReal.ofReal τ⁻¹ * (ENNReal.ofReal ‖η‖)⁻¹ :=
        (wG_le_ball τ η).trans_eq (ofReal_mul_inv_eq _ hτ)
      have h2 : a η ≤ ENNReal.ofReal (M ^ 2) := by
        simp only [ha]
        rw [enorm_sq_eq]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (norm_fourier_le _ _) 2)
      calc wG τ η * a η ≤ ENNReal.ofReal τ⁻¹ * (ENNReal.ofReal ‖η‖)⁻¹ * ENNReal.ofReal (M ^ 2) :=
            mul_le_mul' h1 h2
        _ = ENNReal.ofReal (τ⁻¹ * M ^ 2) * (ENNReal.ofReal ‖η‖)⁻¹ := by
            rw [ENNReal.ofReal_mul (by positivity)]; ring
    · rw [hind, indicator_of_notMem hη, zero_add]
      have hρη : ρ ≤ ‖η‖ := by simpa [mem_ball, dist_zero_right] using hη
      refine mul_le_mul' ?_ le_rfl
      rw [wG, ENNReal.ofReal_inv_of_pos (mul_pos hτ hρ)]
      refine ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal ?_)
      have : τ * ρ ≤ τ * ‖η‖ := mul_le_mul_of_nonneg_left hρη hτ.le
      nlinarith [sq_nonneg ‖η‖]
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_add_left hindm, lintegral_const_mul _ ham, hind,
    lintegral_indicator measurableSet_ball, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_ball_inv_scale hρ, ha, lintegral_comp_smul_eq
      ((continuous_fourier_of_integrable hf).measurable.eNorm.pow_const 2),
    lintegral_fourier_sq hf hf2]

end Gamma

/-! ## Section 3: `G_T → ∇h` in `L²` -/

section GL2

variable {h : R3 → ℝ} {a : R3 → R3} {B R : ℝ}

/-- **(3.5) in `L²`**: `‖G_{T,m} − ⟪a, e_m⟫‖₂² → 0`. -/
theorem tendsto_integral_sq_molG_sub (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume) (m : Fin 3) :
    Tendsto (fun T => ∫ x, ‖(molG T (expW h) h m : R3 → ℂ) x -
      ((inner ℝ (a x) (unitE m) : ℝ) : ℂ)‖ ^ 2) atTop (𝓝 0) := by
  have hl : LocallyIntegrable h := hh.locallyIntegrable (by norm_num)
  set am : R3 → ℝ := fun x => inner ℝ (a x) (unitE m) with hamdef
  have ham2 : MemLp am 2 volume := ha.inner_const _
  have hami : Integrable fun x => am x ^ 2 := by simpa [sq_abs] using ham2.norm.integrable_sq
  set u : ℝ → R3 → ℝ := fun T x => fderiv ℝ (molH T h) x (unitE m) - am x with hudef
  have hu2 : ∀ T, Integrable fun x => u T x ^ 2 := by
    intro T
    have hmem := ((memLp_molH_and_integral_sq_le T ham2).1).sub ham2
    have := hmem.norm.integrable_sq
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp [u, fderiv_molH_apply T hl hw, am, sq_abs]
  have hulim : Tendsto (fun T => ∫ x, u T x ^ 2) atTop (𝓝 0) := by
    have := tendsto_integral_sq_fderiv_molH_sub hl hw ha (unitE m)
    simpa [u, am, sq_abs] using this
  have h2 := tendsto_integral_exp_sub_mul hh hB hami
  set A := Real.exp (4 * B)
  have hA1 : 1 ≤ A := one_le_expB hB
  have he1 : ∀ T, Integrable fun x => |Real.exp (2 * (h x - molH T h x)) - 1| * |am x ^ 2| :=
    fun T => (hami.abs.const_mul (A + 1)).mono'
      ((aesm_exp_sub hh T).norm.mul hami.1.norm) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        refine (abs_sub _ _).trans ?_
        rw [abs_of_pos (Real.exp_pos _), abs_one]
        linarith [exp_two_sub_le hB T x])
  have hP : Tendsto (fun T => 2 * A ^ 2 * (∫ x, u T x ^ 2) +
      2 * (A + 1) * ∫ x, |Real.exp (2 * (h x - molH T h x)) - 1| * |am x ^ 2|) atTop
      (𝓝 0) := by
    simpa using (hulim.const_mul (2 * A ^ 2)).add (h2.const_mul (2 * (A + 1)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hP
    (Eventually.of_forall fun T => integral_nonneg fun _ => by positivity) ?_
  refine Eventually.of_forall fun T => ?_
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hu2 T).const_mul _)
    ((he1 T).const_mul _)]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
    (((hu2 T).const_mul _).add ((he1 T).const_mul _)) ?_
  filter_upwards [molCoef_ae' T hh hB hR] with x ⟨_, _, e3⟩
  rw [e3 m, expW_eq, coefG_exp T hl, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]
  set E := Real.exp (2 * (h x - molH T h x))
  have hE := exp_two_sub_le hB T x
  have hE0 : 0 < E := Real.exp_pos _
  have e : E * fderiv ℝ (molH T h) x (unitE m) - am x = E * u T x + (E - 1) * am x := by
    simp only [u]; ring
  rw [e]
  have h1 : (E * u T x + (E - 1) * am x) ^ 2 ≤ 2 * (E * u T x) ^ 2 + 2 * ((E - 1) * am x) ^ 2 := by
    nlinarith [sq_nonneg (E * u T x - (E - 1) * am x)]
  have h2' : (E * u T x) ^ 2 ≤ A ^ 2 * u T x ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hE0.le hE 2) (sq_nonneg _)
  have h3 : ((E - 1) * am x) ^ 2 ≤ (A + 1) * (|E - 1| * |am x ^ 2|) := by
    rw [mul_pow, abs_of_nonneg (sq_nonneg (am x)), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]
    have : |E - 1| ≤ A + 1 := by
      refine (abs_sub _ _).trans ?_; rw [abs_of_pos hE0, abs_one]; linarith
    nlinarith [abs_nonneg (E - 1)]
  nlinarith

end GL2

end MathlibExt.Analysis.Scattering.W12MollifiedRates3D
