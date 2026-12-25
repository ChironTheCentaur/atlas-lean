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

* `tendsto_integral_sq_molG_sub`: `G_T → ∇h` in `L²`.
* `lintegral_wG_fourier_le`: the split of `Γ_τ(|f̂|²)` at radius `ρ` (ball scaling + Plancherel).
* `tendsto_gammaW_qSrc`: `Γ_T(q_T) → 0` for b5's source `q_T = V_g + div G_T`;
  `gammaW_antitone` makes it uniform for `τ ≥ T`.

Status: PARTIAL (PT4f-4). `T²‖h − H_T‖₂² → 0` (hence `τ³‖r_T‖₂² = o(T)`) is proved in the
thread "Prove smoothing rate" as `tendsto_sq_mul_integral_sq_sub_molH`.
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
    ((continuous_fourier_of_integrable hf).comp
      (continuous_const_smul _)).measurable.eNorm.pow_const 2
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

/-! ## Section 4: the three `Γ` pieces tend to zero -/

section GammaLim

open MathlibExt.Analysis.Scattering.W12LowPiecesHS3D
open MathlibExt.Analysis.Scattering.W12SourceBound3D

theorem lintegral_enorm_sq_lt_top {g : R3 → ℂ} (hg2 : MemLp g 2) :
    ∫⁻ x, ‖g x‖ₑ ^ 2 < ⊤ := by
  have hi : Integrable (fun x => ‖g x‖ ^ 2) := hg2.integrable_norm_pow (by norm_num)
  have := hi.2
  simpa [HasFiniteIntegral, eNorm_pow] using this

theorem wG_mul_sq_tendsto (η : R3) :
    Tendsto (fun T : ℝ => wG T η * ENNReal.ofReal (‖η‖ ^ 2)) atTop (𝓝 0) := by
  rcases eq_or_ne ‖η‖ 0 with h0 | h0
  · simp [h0]
  have hpos : 0 < ‖η‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  rw [show (0 : ℝ≥0∞) = 0 * ENNReal.ofReal (‖η‖ ^ 2) by simp]
  refine ENNReal.Tendsto.mul_const ?_ (Or.inr ENNReal.ofReal_ne_top)
  have h1 : Tendsto (fun T : ℝ => ‖η‖ ^ 2 + T * ‖η‖) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const hpos)
  have h2 : Tendsto (fun T : ℝ => ENNReal.ofReal (‖η‖ ^ 2 + T * ‖η‖)) atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp h1
  have h3 := ENNReal.inv_top ▸ tendsto_inv_iff.2 h2
  simpa [wG] using h3

/-- **The `div G∞` piece**: `∫ w_T |η|² |ĝ|² → 0` for a fixed `g ∈ L¹ ∩ L²` (dominated
convergence, `w_T |η|² ≤ 1`). -/
theorem tendsto_lintegral_wG_sq_fourier {g : R3 → ℂ} (hg : Integrable g) (hg2 : MemLp g 2) :
    Tendsto (fun T : ℝ => ∫⁻ η, wG T η * ENNReal.ofReal (‖η‖ ^ 2) *
      ‖𝓕 g ((2 * π)⁻¹ • η)‖ₑ ^ 2) atTop (𝓝 0) := by
  have hm : Measurable fun η => ‖𝓕 g ((2 * π)⁻¹ • η)‖ₑ ^ 2 :=
    ((continuous_fourier_of_integrable hg).comp
      (continuous_const_smul _)).measurable.eNorm.pow_const 2
  have hfin : ∫⁻ η, ‖𝓕 g ((2 * π)⁻¹ • η)‖ₑ ^ 2 ≠ ⊤ := by
    rw [lintegral_comp_smul_eq ((continuous_fourier_of_integrable hg).measurable.eNorm.pow_const 2),
      lintegral_fourier_sq hg hg2]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    exact (lintegral_enorm_sq_lt_top hg2).ne
  have := tendsto_lintegral_filter_of_dominated_convergence (μ := (volume : Measure R3))
    (l := atTop) (F := fun T η => wG T η * ENNReal.ofReal (‖η‖ ^ 2) * ‖𝓕 g ((2 * π)⁻¹ • η)‖ₑ ^ 2)
    (f := fun _ => 0) (fun η => ‖𝓕 g ((2 * π)⁻¹ • η)‖ₑ ^ 2)
    (Eventually.of_forall fun T => ((measurable_wG T).mul (by fun_prop)).mul hm) ?_ hfin ?_
  · simpa using this
  · filter_upwards [eventually_gt_atTop 0] with T hT
    refine Eventually.of_forall fun η => ?_
    calc _ ≤ 1 * ‖𝓕 g ((2 * π)⁻¹ • η)‖ₑ ^ 2 := mul_le_mul' (wG_mul_sq_le hT η) le_rfl
      _ = _ := one_mul _
  · refine Eventually.of_forall fun η => ?_
    simpa using ENNReal.Tendsto.mul_const (wG_mul_sq_tendsto η)
      (Or.inr (ENNReal.pow_ne_top eNorm_ne_top) : (0 : ℝ≥0∞) ≠ 0 ∨
        ‖𝓕 g ((2 * π)⁻¹ • η)‖ₑ ^ 2 ≠ ⊤)

variable {h : R3 → ℝ} {a : R3 → R3} {B R : ℝ}

theorem norm_molVg_ae_le {T : ℝ} (hT : 0 ≤ T) (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) :
    ∀ᵐ x ∂(volume : Measure R3), ‖(molVg T h : R3 → ℂ) x‖ ≤ ‖(molV T (expW h) h : R3 → ℂ) x‖ ∧
      ‖(molVg T h : R3 → ℂ) x‖ ≤ T := by
  filter_upwards [toLinf_ae (memLp_molVg hT hh), molCoef_ae' T hh hB hR] with x hx ⟨_, e2, _⟩
  rw [molVg] at *
  rw [hx, e2, expW_eq, coefV_exp T (hh.locallyIntegrable (by norm_num)), Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (le_min (molVr_nonneg T h x) hT)]
  refine ⟨(min_le_left _ _).trans (le_of_eq ?_), min_le_right _ _⟩
  exact (abs_of_nonneg (molVr_nonneg T h x)).symm

theorem integrable_molVg {T : ℝ} (hT : 0 ≤ T) (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) : Integrable fun x => (molVg T h : R3 → ℂ) x :=
  (integrable_molV T hh hB hR).norm.mono' (Lp.aestronglyMeasurable _)
    ((norm_molVg_ae_le hT hh hB hR).mono fun _ hx => hx.1)

/-- `∫‖V_T‖` stays bounded: eventually `≤ ∫|a|² + 1`. -/
theorem eventually_integral_norm_molV_le (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume) :
    ∀ᶠ T in atTop, ∫ x, ‖(molV T (expW h) h : R3 → ℂ) x‖ ≤
      (∫ x, ∑ m, (inner ℝ (a x) (unitE m)) ^ 2) + 1 := by
  set w : R3 → ℝ := fun x => ∑ m, (inner ℝ (a x) (unitE m)) ^ 2
  have hwi : Integrable w := by
    refine integrable_finsetSum _ fun m _ => ?_
    have hm : MemLp (fun x => inner ℝ (a x) (unitE m)) 2 volume := ha.inner_const _
    simpa [sq_abs] using hm.norm.integrable_sq
  have hV := tendsto_coefV hh hB hw ha
  filter_upwards [hV.eventually (ge_mem_nhds zero_lt_one)] with T hT
  have hVi : Integrable fun x => coefV (fun y => Real.exp (2 * h y)) (molChi T h) x -
      ((w x : ℝ) : ℂ) :=
    ((integrable_molV T hh hB hR).congr (by
      filter_upwards [molCoef_ae' T hh hB hR] with x ⟨_, e2, _⟩
      rw [e2]; rfl)).sub (Complex.ofRealCLM.integrable_comp hwi)
  calc ∫ x, ‖(molV T (expW h) h : R3 → ℂ) x‖
      ≤ ∫ x, (‖coefV (fun y => Real.exp (2 * h y)) (molChi T h) x - ((w x : ℝ) : ℂ)‖ + w x) := by
        refine integral_mono_ae (integrable_molV T hh hB hR).norm (hVi.norm.add hwi) ?_
        filter_upwards [molCoef_ae' T hh hB hR] with x ⟨_, e2, _⟩
        rw [e2]
        have hw0 : 0 ≤ w x := Finset.sum_nonneg fun _ _ => sq_nonneg _
        calc ‖coefV (expW h) (molChi T h) x‖ ≤
            ‖coefV (expW h) (molChi T h) x - ((w x : ℝ) : ℂ)‖ + ‖((w x : ℝ) : ℂ)‖ :=
              norm_le_norm_sub_add _ _
          _ = _ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0]; rfl
    _ = (∫ x, ‖coefV (fun y => Real.exp (2 * h y)) (molChi T h) x - ((w x : ℝ) : ℂ)‖) +
          ∫ x, w x := integral_add hVi.norm hwi
    _ ≤ _ := by linarith

/-- **The `V_g` piece**: `Γ_T(|V̂_g|²) → 0`, from the split at `ρ = T^{1/4}`:
`≤ M² J/√T + (2π)³ M/T^{1/4}` with `M` a bound on `‖V_T‖₁`. -/
theorem tendsto_lintegral_wG_molVg (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume) :
    Tendsto (fun T : ℝ => ∫⁻ η, wG T η *
      ‖𝓕 (molVg T h : R3 → ℂ) ((2 * π)⁻¹ • η)‖ₑ ^ 2) atTop (𝓝 0) := by
  set Mb := (∫ x, ∑ m, (inner ℝ (a x) (unitE m)) ^ 2) + 1
  have hMb0 : 0 ≤ Mb := by
    have : 0 ≤ ∫ x, ∑ m, (inner ℝ (a x) (unitE m)) ^ 2 :=
      integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  set U : ℝ → ℝ≥0∞ := fun T => ENNReal.ofReal (Mb ^ 2 / √T) * ballJ +
    ENNReal.ofReal ((2 * π) ^ 3 * Mb / √(√T))
  have hU : Tendsto U atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => Mb ^ 2 / √T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    have h2 : Tendsto (fun T : ℝ => (2 * π) ^ 3 * Mb / √(√T)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop)
    have e1 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (Or.inr ballJ_lt_top.ne)
    have e2 := ENNReal.tendsto_ofReal h2
    simpa [U] using e1.add e2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0, eventually_integral_norm_molV_le hh hB hR hw ha]
    with T hT hM
  have hVi := integrable_molVg hT.le hh hB hR
  have hV2 := memLp_two_of_Linf (molVg T h) hVi
  set M := ∫ x, ‖(molVg T h : R3 → ℂ) x‖
  have hM0 : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hMM : M ≤ Mb := (integral_mono_ae hVi.norm (integrable_molV T hh hB hR).norm
    ((norm_molVg_ae_le hT.le hh hB hR).mono fun _ hx => hx.1)).trans hM
  set ρ := √(√T)
  have hs : 0 < √T := Real.sqrt_pos.2 hT
  have hρ : 0 < ρ := Real.sqrt_pos.2 hs
  have hρ2 : ρ ^ 2 = √T := Real.sq_sqrt hs.le
  have hT2 : √T ^ 2 = T := Real.sq_sqrt hT.le
  have hL := lintegral_wG_fourier_le hVi hV2 hT hρ
  -- `∫|V_g|² ≤ T ∫|V_g|`
  have hsq : ∫⁻ x, ‖(molVg T h : R3 → ℂ) x‖ₑ ^ 2 ≤ ENNReal.ofReal (T * M) := by
    rw [ENNReal.ofReal_mul hT.le, ofReal_integral_norm_eq_lintegral_eNorm hVi,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [norm_molVg_ae_le hT.le hh hB hR] with x hx
    rw [sq]
    refine mul_le_mul' ?_ le_rfl
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hx.2
  refine hL.trans (add_le_add ?_ ?_)
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    rw [hρ2]
    have : T⁻¹ * √T = 1 / √T := by
      nth_rewrite 1 [← hT2]
      field_simp
    calc T⁻¹ * M ^ 2 * √T = M ^ 2 * (T⁻¹ * √T) := by ring
      _ = M ^ 2 / √T := by rw [this]; ring
      _ ≤ Mb ^ 2 / √T := by gcongr
  · calc ENNReal.ofReal (T * ρ)⁻¹ * (ENNReal.ofReal ((2 * π) ^ 3) *
          ∫⁻ x, ‖(molVg T h : R3 → ℂ) x‖ₑ ^ 2)
        ≤ ENNReal.ofReal (T * ρ)⁻¹ * (ENNReal.ofReal ((2 * π) ^ 3) * ENNReal.ofReal (T * M)) := by
          gcongr
      _ = ENNReal.ofReal ((T * ρ)⁻¹ * ((2 * π) ^ 3 * (T * M))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have e : (T * ρ)⁻¹ * ((2 * π) ^ 3 * (T * M)) = (2 * π) ^ 3 * M / ρ := by
            field_simp
          rw [e]
          gcongr

theorem lintegral_enorm_sq_eq {g : R3 → ℂ} (hg2 : MemLp g 2) :
    ∫⁻ x, ‖g x‖ₑ ^ 2 = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal (hg2.integrable_norm_pow (by norm_num))
    (Eventually.of_forall fun x => by positivity)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The complex gradient component `⟪a, e_m⟫`. -/
def aC (a : R3 → R3) (m : Fin 3) (x : R3) : ℂ := ((inner ℝ (a x) (unitE m) : ℝ) : ℂ)

theorem memLp_aC (ha : MemLp a 2 volume) (m : Fin 3) : MemLp (aC a m) 2 volume := by
  have hm : MemLp (fun x => inner ℝ (a x) (unitE m)) 2 volume := ha.inner_const _
  exact Complex.ofRealCLM.comp_memLp' hm

theorem integrable_aC (hh : MemLp h 2 volume) (hR : ∀ y, R < ‖y‖ → h y = 0)
    (hw : HasWeakGrad h a) (ha : MemLp a 2 volume) (m : Fin 3) : Integrable (aC a m) := by
  set S := closedBall (0 : R3) (R + 1)
  have hfin : (volume : Measure R3) S ≠ ⊤ := measure_closedBall_lt_top.ne
  have : IsFiniteMeasure ((volume : Measure R3).restrict S) := isFiniteMeasure_restrict.2 hfin
  have hon : IntegrableOn (aC a m) S := ((memLp_aC ha m).restrict _).integrable (by norm_num)
  refine (hon.integrable_indicator isClosed_closedBall.measurableSet).congr ?_
  filter_upwards [ae_inner_eq_zero_of_far hR (hh.locallyIntegrable (by norm_num)) hw ha
    (unitE m)] with x hx
  by_cases hxS : x ∈ S
  · simp [indicator_of_mem hxS]
  · have hlt : R + 1 < ‖x‖ := by
      rw [mem_closedBall, dist_zero_right, not_le] at hxS; exact hxS
    simp [hxS, aC, hx hlt]

/-- **The `div(G_T − ∇h)` piece**: `∫ |(G_T − a)^|² → 0` (Plancherel and `G_T → a` in `L²`). -/
theorem tendsto_lintegral_fourier_molG_sub (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume) (m : Fin 3) :
    Tendsto (fun T : ℝ => ∫⁻ η, ‖𝓕 (fun x => (molG T (expW h) h m : R3 → ℂ) x - aC a m x)
      ((2 * π)⁻¹ • η)‖ₑ ^ 2) atTop (𝓝 0) := by
  have hT : ∀ T : ℝ, ∫⁻ η, ‖𝓕 (fun x => (molG T (expW h) h m : R3 → ℂ) x - aC a m x)
      ((2 * π)⁻¹ • η)‖ₑ ^ 2 = ENNReal.ofReal ((2 * π) ^ 3) *
        ENNReal.ofReal (∫ x, ‖(molG T (expW h) h m : R3 → ℂ) x - aC a m x‖ ^ 2) := by
    intro T
    have hi : Integrable fun x => (molG T (expW h) h m : R3 → ℂ) x - aC a m x :=
      (integrable_molG T hh hB hR m).sub (integrable_aC hh hR hw ha m)
    have h2 : MemLp (fun x => (molG T (expW h) h m : R3 → ℂ) x - aC a m x) 2 volume :=
      (memLp_two_of_Linf _ (integrable_molG T hh hB hR m)).sub (memLp_aC ha m)
    rw [lintegral_comp_smul_eq ((continuous_fourier_of_integrable hi).measurable.eNorm.pow_const 2),
      lintegral_fourier_sq hi h2, lintegral_enorm_sq_eq h2]
  simp only [hT]
  have := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal
    (tendsto_integral_sq_molG_sub hh hB hR hw ha m)) (Or.inr ENNReal.ofReal_ne_top)
    (a := ENNReal.ofReal ((2 * π) ^ 3))
  simpa [aC] using this

/-- **`Γ_T(q_T) → 0`** for the source `q_T = V_g + div G_T` of the low pieces (b5's
`gammaW T (qSrc V_g G_T)`): split `Ĝ_T = (G_T − ∇h)^ + (∇h)^`. -/
theorem tendsto_gammaW_qSrc (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume) :
    Tendsto (fun T : ℝ => gammaW T (qSrc (molVg T h) (molG T (expW h) h))) atTop (𝓝 0) := by
  set r : ℝ := (2 * π)⁻¹
  set X : ℝ → R3 → ℝ≥0∞ := fun T η => wG T η * ‖𝓕 (molVg T h : R3 → ℂ) (r • η)‖ₑ ^ 2
  set D : ℝ → Fin 3 → R3 → ℝ≥0∞ := fun T m η =>
    ‖𝓕 (fun x => (molG T (expW h) h m : R3 → ℂ) x - aC a m x) (r • η)‖ₑ ^ 2
  set C : ℝ → Fin 3 → R3 → ℝ≥0∞ := fun T m η =>
    wG T η * ENNReal.ofReal (‖η‖ ^ 2) * ‖𝓕 (aC a m) (r • η)‖ₑ ^ 2
  have hXm : ∀ T, 0 ≤ T → Measurable (X T) := fun T hT => (measurable_wG T).mul
    (((continuous_fourier_of_integrable (integrable_molVg hT hh hB hR)).comp
      (continuous_const_smul r)).measurable.eNorm.pow_const 2)
  have hDm : ∀ T m, Measurable (D T m) := fun T m =>
    ((continuous_fourier_of_integrable ((integrable_molG T hh hB hR m).sub
      (integrable_aC hh hR hw ha m))).comp (continuous_const_smul r)).measurable.eNorm.pow_const 2
  have hCm : ∀ T m, Measurable (C T m) := fun T m => ((measurable_wG T).mul
    (ENNReal.measurable_ofReal.comp (by fun_prop))).mul
    (((continuous_fourier_of_integrable (integrable_aC hh hR hw ha m)).comp
      (continuous_const_smul r)).measurable.eNorm.pow_const 2)
  set U : ℝ → ℝ≥0∞ := fun T => 2 * (∫⁻ η, X T η) +
    12 * ∑ m, ((∫⁻ η, D T m η) + ∫⁻ η, C T m η)
  have hU : Tendsto U atTop (𝓝 0) := by
    have hX := tendsto_lintegral_wG_molVg hh hB hR hw ha
    have hD := tendsto_lintegral_fourier_molG_sub hh hB hR hw ha
    have hC := fun m => tendsto_lintegral_wG_sq_fourier (integrable_aC hh hR hw ha m)
      (memLp_aC ha m)
    have hS : Tendsto (fun T => ∑ m, ((∫⁻ η, D T m η) + ∫⁻ η, C T m η)) atTop (𝓝 0) := by
      have := tendsto_finsetSum Finset.univ fun m (_ : m ∈ Finset.univ) => (hD m).add (hC m)
      simp only [add_zero, Finset.sum_const_zero] at this
      exact this
    have := (ENNReal.Tendsto.const_mul (a := 2) hX (Or.inr (by simp))).add
      (ENNReal.Tendsto.const_mul (a := 12) hS (Or.inr (by simp)))
    simp only [mul_zero, add_zero] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  -- pointwise
  have pt : ∀ η, wG T η * qSrc (molVg T h) (molG T (expW h) h) η ≤
      2 * X T η + 12 * ∑ m, (D T m η + C T m η) := by
    intro η
    set b : Fin 3 → ℂ := fun m => 𝓕 (molG T (expW h) h m : R3 → ℂ) (r • η)
    have hq : qSrc (molVg T h) (molG T (expW h) h) η ≤
        2 * ‖𝓕 (molVg T h : R3 → ℂ) (r • η)‖ₑ ^ 2 +
          2 * (3 * ENNReal.ofReal (‖η‖ ^ 2) * ∑ m, ‖b m‖ₑ ^ 2) :=
      (enorm_add_sq_le _ _).trans (add_le_add le_rfl (mul_le_mul' le_rfl
        (enorm_div_part_le η b)))
    have hb : ∀ m, ‖b m‖ₑ ^ 2 ≤ 2 * D T m η + 2 * ‖𝓕 (aC a m) (r • η)‖ₑ ^ 2 := by
      intro m
      have e : b m = 𝓕 (fun x => (molG T (expW h) h m : R3 → ℂ) x - aC a m x) (r • η) +
          𝓕 (aC a m) (r • η) := by
        rw [fourier_sub_int (integrable_molG T hh hB hR m) (integrable_aC hh hR hw ha m)]
        simp [b]
      rw [e]; exact enorm_add_sq_le _ _
    have hws := wG_mul_sq_le hT η
    have hsum : ENNReal.ofReal (‖η‖ ^ 2) * ∑ m, ‖b m‖ₑ ^ 2 ≤
        ∑ m, (ENNReal.ofReal (‖η‖ ^ 2) * (2 * D T m η) +
          2 * (ENNReal.ofReal (‖η‖ ^ 2) * ‖𝓕 (aC a m) (r • η)‖ₑ ^ 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      calc ENNReal.ofReal (‖η‖ ^ 2) * ‖b m‖ₑ ^ 2
          ≤ ENNReal.ofReal (‖η‖ ^ 2) * (2 * D T m η + 2 * ‖𝓕 (aC a m) (r • η)‖ₑ ^ 2) :=
            mul_le_mul' le_rfl (hb m)
        _ = _ := by ring
    calc wG T η * qSrc (molVg T h) (molG T (expW h) h) η
        ≤ wG T η * (2 * ‖𝓕 (molVg T h : R3 → ℂ) (r • η)‖ₑ ^ 2 +
            2 * (3 * ENNReal.ofReal (‖η‖ ^ 2) * ∑ m, ‖b m‖ₑ ^ 2)) := mul_le_mul' le_rfl hq
      _ = 2 * X T η + 6 * (wG T η * (ENNReal.ofReal (‖η‖ ^ 2) * ∑ m, ‖b m‖ₑ ^ 2)) := by
          simp only [X]; ring
      _ ≤ 2 * X T η + 6 * (wG T η * ∑ m, (ENNReal.ofReal (‖η‖ ^ 2) * (2 * D T m η) +
            2 * (ENNReal.ofReal (‖η‖ ^ 2) * ‖𝓕 (aC a m) (r • η)‖ₑ ^ 2))) := by gcongr
      _ = 2 * X T η + 12 * ∑ m, ((wG T η * ENNReal.ofReal (‖η‖ ^ 2)) * D T m η + C T m η) := by
          simp only [C, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ 2 * X T η + 12 * ∑ m, (D T m η + C T m η) := by
          gcongr with m
          calc (wG T η * ENNReal.ofReal (‖η‖ ^ 2)) * D T m η ≤ 1 * D T m η :=
                mul_le_mul' hws le_rfl
            _ = D T m η := one_mul _
  rw [gammaW_eq_wG]
  refine (lintegral_mono pt).trans (le_of_eq ?_)
  rw [lintegral_add_left ((hXm T hT.le).const_mul 2), lintegral_const_mul _ (hXm T hT.le),
    lintegral_const_mul' _ _ (by simp),
    lintegral_finsetSum (f := fun m a => D T m a + C T m a) _
      fun m _ => (hDm T m).add (hCm T m)]
  simp only [U]
  congr 2
  refine Finset.sum_congr rfl fun m _ => lintegral_add_left (hDm T m) _

/-- `τ ↦ Γ_τ(G)` is antitone (the weight decreases in `τ`). -/
theorem gammaW_antitone (G : R3 → ℝ≥0∞) : Antitone fun τ : ℝ => gammaW τ G := by
  intro τ₁ τ₂ hτ
  refine lintegral_mono fun η => mul_le_mul' ?_ le_rfl
  refine ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal ?_)
  have := mul_le_mul_of_nonneg_right hτ (norm_nonneg η)
  linarith

theorem measurable_gammaW_toReal (G : R3 → ℝ≥0∞) :
    Measurable fun τ : ℝ => (gammaW τ G).toReal :=
  ENNReal.measurable_toReal.comp (gammaW_antitone G).measurable

/-- **Uniformly on `[T, 2T]`**: `sup_{τ ≥ T} Γ_τ(q_T) → 0`. -/
theorem tendsto_gammaW_qSrc_toReal (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume) :
    Tendsto (fun T : ℝ => (gammaW T (qSrc (molVg T h) (molG T (expW h) h))).toReal) atTop
      (𝓝 0) := by
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_gammaW_qSrc hh hB hR hw ha)
  simpa [Function.comp_def] using this

end GammaLim

end MathlibExt.Analysis.Scattering.W12MollifiedRates3D
