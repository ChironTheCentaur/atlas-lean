/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12FrameInstance3D

/-!
# Uniform constants for the mollified family (RC1, PT4f-3)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, proof of Lemma 3.2: the tail packages of PT4a exist at
**one** fixed `(λ, R, C, δ, δ')` for every `T ≥ 1`, every `τ ∈ [T, 2T]` and every frame.

For `γ = e^{2h}` with `|h| ≤ B`, `h = 0` off a ball, and the mollified family `χ_T = e^{-H_T}`
(`W12MollifiedFamily3D`):

* `abs_fderiv_molH_le`: `|∂_e H_T| ≤ B κ T ‖e‖` with `κ = ∫ ‖Dρ₁‖` (kernel scaling).
* `norm_molR_le`, `norm_molG_le`: `‖r_T‖_∞ ≤ e^{4B}`, `‖G_T‖_∞ ≤ e^{4B} B κ T`.
* The split `V_T = V_g + V_b` with `V_g = min(V_T, T)` (`molVg`) and `V_b = (V_T − T)⁺ ≥ 0`
  (`molVb`), `V_b ≤ 3 e^{4B} (B κ T)²` (`molMb`), continuous and compactly supported.
* `exists_uniform_consts`: one `(R, C, δ, δ')` meeting every hypothesis `hr hRl hK hC1 hC2
  hsmall` of `exists_tailPackage` at `λ = e^{-4B}`, for all `T ≥ 1`, `τ ∈ [T, 2T]`, frames `F`.
* `exists_tailPackage_mol`: hence a tail package for the mollified coefficients at those fixed
  constants, given the three low-piece Bessel bounds (b5, `lowPieces_besselBound`).

Status: DONE (PT4f-3).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12UniformConstants3D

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
open MathlibExt.Analysis.Scattering.W12HighCoercive3D
open MathlibExt.Analysis.Scattering.W12RefOpBound3D
open MathlibExt.Analysis.Scattering.W12ReferenceOp3D
open Filter Set Metric Topology

/-! ## Section 1: the gradient of `H_T` is `O(T)` -/

/-- `κ = ∫ ‖Dρ₁‖`, the `L¹` norm of the derivative of the unit-scale kernel. -/
def molKap : ℝ := ∫ s, ‖fderiv ℝ (molKer 1) s‖

theorem molKap_nonneg : 0 ≤ molKap := integral_nonneg fun _ => norm_nonneg _

/-- **Kernel scaling of the derivative**: `Dρ_ε(t) = ε⁻⁴ Dρ₁(ε⁻¹ t)`. -/
theorem fderiv_molKer_scale (T : ℝ) (t : R3) :
    fderiv ℝ (molKer T) t =
      ((molEps T)⁻¹ ^ 3 * (molEps T)⁻¹) • fderiv ℝ (molKer 1) ((molEps T)⁻¹ • t) := by
  set c := (molEps T)⁻¹
  have hfun : molKer T = fun x => c ^ 3 * molKer 1 (c • x) := funext (molKer_eq_scale T)
  have hd1 : HasFDerivAt (molKer 1) (fderiv ℝ (molKer 1) (c • t)) (c • t) :=
    ((contDiff_molKer 1 (n := 1)).differentiable one_ne_zero _).hasFDerivAt
  have hs : HasFDerivAt (fun x : R3 => c • x) (c • ContinuousLinearMap.id ℝ R3) t :=
    (hasFDerivAt_id t).const_smul c
  have hc := ((hd1.comp t hs).const_mul (c ^ 3)).fderiv
  simp only [Function.comp_def] at hc
  rw [hfun, hc]
  ext1 e
  simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_id', id_eq, map_smul,
    smul_eq_mul]
  ring

theorem integrable_norm_fderiv_molKer (T : ℝ) : Integrable fun t => ‖fderiv ℝ (molKer T) t‖ :=
  (((contDiff_molKer T (n := 1)).continuous_fderiv one_ne_zero).norm
    ).integrable_of_hasCompactSupport
    ((hasCompactSupport_molKer T).fderiv ℝ).norm

/-- `∫ ‖Dρ_ε‖ = ε⁻¹ κ`. -/
theorem integral_norm_fderiv_molKer (T : ℝ) :
    ∫ t, ‖fderiv ℝ (molKer T) t‖ = (molEps T)⁻¹ * molKap := by
  have hε := molEps_pos T
  have hsc := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure R3)
    (fun s => ‖fderiv ℝ (molKer 1) s‖) hε.le
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at hsc
  simp only [fderiv_molKer_scale T, norm_smul, Real.norm_eq_abs, integral_const_mul, hsc]
  rw [abs_of_pos (by positivity), molKap]
  field_simp

/-- **`|∂_e H_T(x)| ≤ B ε⁻¹ κ ‖e‖`** for `|h| ≤ B`. -/
theorem abs_fderiv_molH_le (T : ℝ) {h : R3 → ℝ} {B : ℝ} (hh : LocallyIntegrable h)
    (hB : ∀ x, |h x| ≤ B) (x e : R3) :
    |fderiv ℝ (molH T h) x e| ≤ B * molKap * (molEps T)⁻¹ * ‖e‖ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  rw [fderiv_molH_eq_kernel T hh, ← Real.norm_eq_abs]
  calc ‖∫ t, fderiv ℝ (molKer T) t e * h (x - t)‖
      ≤ ∫ t, ‖fderiv ℝ (molKer T) t‖ * (‖e‖ * B) := by
        refine norm_integral_le_of_norm_le ((integrable_norm_fderiv_molKer T).mul_const _)
          (Eventually.of_forall fun t => ?_)
        rw [norm_mul, Real.norm_eq_abs (h _), ← mul_assoc]
        exact mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (hB _) (abs_nonneg _)
          (by positivity)
    _ = B * molKap * (molEps T)⁻¹ * ‖e‖ := by
        rw [integral_mul_const, integral_norm_fderiv_molKer]; ring


/-! ## Section 2: `L^∞` bounds on the mollified coefficients -/

/-- An a.e. bound bounds the `L^∞` norm. -/
theorem linf_norm_le (u : Lp ℂ ∞ (volume : Measure R3)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂(volume : Measure R3), ‖u x‖ ≤ C) : ‖u‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_exponent_top]
  · exact ENNReal.toReal_le_of_le_ofReal hC (eLpNormEssSup_le_of_ae_bound h)
  · exact Lp.aestronglyMeasurable u

section Coef

variable {h : R3 → ℝ} {B R : ℝ}

theorem B_nonneg (hB : ∀ x, |h x| ≤ B) : 0 ≤ B := (abs_nonneg _).trans (hB 0)

theorem one_le_expB (hB : ∀ x, |h x| ≤ B) : 1 ≤ Real.exp (4 * B) :=
  Real.one_le_exp (by linarith [B_nonneg hB])

theorem exp_two_sub_ge (hB : ∀ x, |h x| ≤ B) (T : ℝ) (x : R3) :
    Real.exp (-(4 * B)) ≤ Real.exp (2 * (h x - molH T h x)) := by
  refine Real.exp_le_exp.mpr ?_
  have h1 := hB x
  have h2 := abs_molH_le T hB x
  have h3 := neg_abs_le (h x - molH T h x)
  have := abs_sub (h x) (molH T h x)
  linarith

theorem invEps_eq {T : ℝ} (hT : 1 ≤ T) : (molEps T)⁻¹ = T := by
  rw [molEps_eq T hT, inv_inv]

theorem expW_eq (h : R3 → ℝ) : expW h = fun y => Real.exp (2 * h y) := rfl

/-- `‖r_T‖_∞ ≤ e^{4B}`. -/
theorem norm_molR_le (T : ℝ) (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) : ‖molR T (expW h) h‖ ≤ Real.exp (4 * B) := by
  refine linf_norm_le _ (Real.exp_pos _).le ?_
  filter_upwards [molCoef_ae' T hh hB hR] with x ⟨e1, _, _⟩
  rw [e1, expW_eq, coefR_exp, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have := exp_two_sub_le hB T x
  have := Real.exp_pos (2 * (h x - molH T h x))
  have := one_le_expB hB
  constructor <;> linarith

/-- `Re r_T ≥ e^{-4B} - 1` a.e. (the ellipticity `hr` at `λ = e^{-4B}`). -/
theorem re_molR_ge (T : ℝ) (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) :
    ∀ᵐ x ∂(volume : Measure R3), Real.exp (-(4 * B)) - 1 ≤ (molR T (expW h) h x).re := by
  filter_upwards [molCoef_ae' T hh hB hR] with x ⟨e1, _, _⟩
  rw [e1, expW_eq, coefR_exp, Complex.ofReal_re]
  linarith [exp_two_sub_ge hB T x]

/-- `‖G_{T,m}‖_∞ ≤ e^{4B} B κ T` for `T ≥ 1`. -/
theorem norm_molG_le {T : ℝ} (hT : 1 ≤ T) (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (m : Fin 3) :
    ‖molG T (expW h) h m‖ ≤ Real.exp (4 * B) * (B * molKap * T) := by
  have hB0 := B_nonneg hB
  refine linf_norm_le _ (by have := molKap_nonneg; positivity) ?_
  filter_upwards [molCoef_ae' T hh hB hR] with x ⟨_, _, e3⟩
  rw [e3 m, expW_eq, coefG_exp T (hh.locallyIntegrable (by norm_num)), Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hd := abs_fderiv_molH_le T (hh.locallyIntegrable (by norm_num)) hB x (unitE m)
  rw [invEps_eq hT, W12RefOpBound3D.norm_unitE, mul_one] at hd
  exact mul_le_mul (exp_two_sub_le hB T x) hd (abs_nonneg _) (Real.exp_pos _).le

/-! ### The split `V_T = V_g + V_b` -/

/-- `V_T = e^{2(h - H_T)} |∇H_T|²` (real). -/
def molVr (T : ℝ) (h : R3 → ℝ) (x : R3) : ℝ :=
  Real.exp (2 * (h x - molH T h x)) * ∑ m, (fderiv ℝ (molH T h) x (unitE m)) ^ 2

theorem molVr_nonneg (T : ℝ) (h : R3 → ℝ) (x : R3) : 0 ≤ molVr T h x :=
  mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The bound `M_b = 3 e^{4B} (B κ T)²` on `V_T`. -/
def molMb (B T : ℝ) : ℝ := 3 * Real.exp (4 * B) * (B * molKap * T) ^ 2

theorem molVr_le {T : ℝ} (hT : 1 ≤ T) (hh : LocallyIntegrable h) (hB : ∀ x, |h x| ≤ B)
    (x : R3) : molVr T h x ≤ molMb B T := by
  have hs : ∑ m, (fderiv ℝ (molH T h) x (unitE m)) ^ 2 ≤ 3 * (B * molKap * T) ^ 2 := by
    have : ∀ m, (fderiv ℝ (molH T h) x (unitE m)) ^ 2 ≤ (B * molKap * T) ^ 2 := fun m => by
      have hd := abs_fderiv_molH_le T hh hB x (unitE m)
      rw [invEps_eq hT, W12RefOpBound3D.norm_unitE, mul_one] at hd
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hd 2
    calc _ ≤ ∑ _m : Fin 3, (B * molKap * T) ^ 2 := Finset.sum_le_sum fun m _ => this m
      _ = 3 * (B * molKap * T) ^ 2 := by simp
  unfold molVr molMb
  calc _ ≤ Real.exp (4 * B) * (3 * (B * molKap * T) ^ 2) :=
        mul_le_mul (exp_two_sub_le hB T x) hs (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Real.exp_pos _).le
    _ = _ := by ring

theorem molVr_eq_zero_of_far (hR : ∀ y, R < ‖y‖ → h y = 0) (T : ℝ) {x : R3}
    (hx : R + 1 < ‖x‖) : molVr T h x = 0 := by
  simp [molVr, fderiv_molH_eq_zero_of_far hR T hx]

theorem aesm_molVr (T : ℝ) (hh : MemLp h 2 volume) :
    AEStronglyMeasurable (molVr T h) volume := by
  have hc : Continuous fun x => ∑ m, (fderiv ℝ (molH T h) x (unitE m)) ^ 2 :=
    continuous_finsetSum _ fun m _ =>
      ((((contDiff_molH T (hh.locallyIntegrable (by norm_num)) (n := 1)).continuous_fderiv
        one_ne_zero).clm_apply continuous_const).pow 2)
  exact (Real.continuous_exp.comp_aestronglyMeasurable ((hh.aestronglyMeasurable.sub
    (continuous_molH' T hh).aestronglyMeasurable).const_mul 2)).mul hc.aestronglyMeasurable

theorem aesm_molVr_sub (T : ℝ) (hh : MemLp h 2 volume) :
    AEStronglyMeasurable (fun x => molVr T h x - T) volume :=
  (aesm_molVr T hh).sub aestronglyMeasurable_const

/-- `V_g = min(V_T, T)` in `L^∞`. -/
def molVg (T : ℝ) (h : R3 → ℝ) : Lp ℂ ∞ (volume : Measure R3) :=
  toLinf fun x => ((min (molVr T h x) T : ℝ) : ℂ)

theorem memLp_molVg {T : ℝ} (hT : 0 ≤ T) (hh : MemLp h 2 volume) :
    MemLp (fun x => ((min (molVr T h x) T : ℝ) : ℂ)) ∞ volume := by
  refine memLp_top_of_bound (Complex.continuous_ofReal.comp_aestronglyMeasurable
    ((aesm_molVr T hh).inf aestronglyMeasurable_const)) T (Eventually.of_forall fun x => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor
  · exact le_min (by linarith [molVr_nonneg T h x]) (by linarith)
  · exact min_le_right _ _

/-- `‖V_g‖_∞ ≤ T`. -/
theorem norm_molVg_le {T : ℝ} (hT : 0 ≤ T) (hh : MemLp h 2 volume) : ‖molVg T h‖ ≤ T := by
  refine linf_norm_le _ hT ?_
  filter_upwards [toLinf_ae (memLp_molVg hT hh)] with x hx
  rw [molVg] at *
  rw [hx, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (le_min (molVr_nonneg T h x) hT)]
  exact min_le_right _ _

/-- `V_b`: a measurable version of `(V_T − T)⁺`, clamped to `[0, M_b]`. -/
def molVb (T : ℝ) (h : R3 → ℝ) (hh : MemLp h 2 volume) (B : ℝ) (x : R3) : ℝ :=
  max 0 (min ((aesm_molVr_sub T hh).mk (fun x => molVr T h x - T) x) (molMb B T))

theorem measurable_molVb (T : ℝ) (hh : MemLp h 2 volume) (B : ℝ) :
    Measurable (molVb T h hh B) :=
  measurable_const.max ((aesm_molVr_sub T hh).stronglyMeasurable_mk.measurable.min
    measurable_const)

theorem molVb_nonneg (T : ℝ) (hh : MemLp h 2 volume) (B : ℝ) (x : R3) :
    0 ≤ molVb T h hh B x := le_max_left _ _

theorem molVb_le {T : ℝ} (hT : 1 ≤ T) (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B) (x : R3) :
    molVb T h hh B x ≤ molMb B T := by
  refine max_le ?_ (min_le_right _ _)
  exact (molVr_nonneg T h x).trans (molVr_le hT (hh.locallyIntegrable (by norm_num)) hB x)

theorem molVb_ae {T : ℝ} (hT : 1 ≤ T) (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B) :
    ∀ᵐ x ∂(volume : Measure R3), molVb T h hh B x = max (molVr T h x - T) 0 := by
  filter_upwards [(aesm_molVr_sub T hh).ae_eq_mk] with x hx
  unfold molVb
  rw [← hx]
  have h1 := molVr_le hT (hh.locallyIntegrable (by norm_num)) hB x
  rw [min_eq_left (by linarith), max_comm]

theorem integrable_molVb {T : ℝ} (hT : 1 ≤ T) (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) : Integrable (molVb T h hh B) := by
  refine ((integrable_ind_const (R := R) (molMb B T))).mono'
    (measurable_molVb T hh B).aestronglyMeasurable ?_
  filter_upwards [molVb_ae hT hh hB] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (molVb_nonneg T hh B x)]
  by_cases hxb : x ∈ closedBall (0 : R3) (R + 1)
  · rw [indicator_of_mem hxb]; exact molVb_le hT hh hB x
  · rw [indicator_of_notMem hxb, hx, molVr_eq_zero_of_far hR T (not_mem_ball hxb)]
    simp; linarith

theorem sub_min_eq_max (a b : ℝ) : a - min a b = max (a - b) 0 := by
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right (by linarith)]; ring
  · rw [min_eq_right hab, max_eq_left (by linarith)]

/-- `V_T − V_g = V_b` a.e. (the `hVt` hypothesis). -/
theorem molVt_ae {T : ℝ} (hT : 1 ≤ T) (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) :
    ((molV T (expW h) h - molVg T h : Lp ℂ ∞ (volume : Measure R3)) : R3 → ℂ) =ᵐ[volume]
      fun x => (molVb T h hh B x : ℂ) := by
  filter_upwards [Lp.coeFn_sub (molV T (expW h) h) (molVg T h), molCoef_ae' T hh hB hR,
    toLinf_ae (memLp_molVg (by linarith : (0 : ℝ) ≤ T) hh), molVb_ae hT hh hB]
    with x hs ⟨_, e2, _⟩ hg hb
  rw [hs, Pi.sub_apply, e2, molVg, hg, hb, expW_eq,
    coefV_exp T (hh.locallyIntegrable (by norm_num)), ← sub_min_eq_max, Complex.ofReal_sub]
  rfl

end Coef

/-! ## Section 3: the frame vector and the abstract constant bounds -/

theorem norm_habZeta_le {τ : ℝ} (hτ : 0 ≤ τ) (F : HabFrame) (m : Fin 3) :
    ‖habZeta τ F m‖ ≤ 2 * τ := by
  have h1 : |F.e1 m| ≤ 1 := by
    have := PiLp.norm_apply_le F.e1 m; rwa [Real.norm_eq_abs, F.norm_e1] at this
  have h2 : |F.e2 m| ≤ 1 := by
    have := PiLp.norm_apply_le F.e2 m; rwa [Real.norm_eq_abs, F.norm_e2] at this
  unfold habZeta
  calc _ ≤ ‖(((τ * F.e1 m : ℝ)) : ℂ)‖ + ‖((τ * F.e2 m : ℝ) : ℂ) * Complex.I‖ := norm_sub_le _ _
    _ = |τ| * |F.e1 m| + |τ| * |F.e2 m| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
    _ ≤ τ * 1 + τ * 1 := by
        rw [abs_of_nonneg hτ]
        gcongr
    _ = 2 * τ := by ring

/-- **The coercivity constant is `O(τ²)`**: `coerK ≤ τ² K₀`. -/
theorem coerK_le {lam A g τ : ℝ} (hlam : 0 < lam) (hA : 0 ≤ A) (hτ : 1 ≤ τ)
    {ζ : Fin 3 → ℂ} {r V : Lp ℂ ∞ (volume : Measure R3)} {G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)}
    (hr : ‖r‖ ≤ A) (hζ : ∀ m, ‖ζ m‖ ≤ 2 * τ) (hG : ∀ m, ‖G m‖ ≤ g * τ) (hV : ‖V‖ ≤ τ) :
    coerK lam ζ r V G ≤ τ ^ 2 * (3 * ((4 * A + 2 * g) ^ 2 / (2 * lam) + 4 * A) + 1) := by
  have hτ0 : 0 ≤ τ := by linarith
  have hterm : ∀ m, (2 * ‖r‖ * ‖ζ m‖ + 2 * ‖G m‖) ^ 2 / (2 * lam) + ‖r‖ * ‖ζ m‖ ^ 2 ≤
      τ ^ 2 * ((4 * A + 2 * g) ^ 2 / (2 * lam) + 4 * A) := fun m => by
    calc _ ≤ (2 * A * (2 * τ) + 2 * (g * τ)) ^ 2 / (2 * lam) + A * (2 * τ) ^ 2 := by
          gcongr
          · exact hζ m
          · exact hG m
          · exact hζ m
      _ = _ := by ring
  unfold coerK
  rw [Fin.sum_univ_three]
  have := hterm 0; have := hterm 1; have := hterm 2
  nlinarith

/-- **The high-frequency constant is `O(1)`**: `hiK(√2, √2/(Rτ)) ≤ 54 A + 12 g + 2`. -/
theorem hiK_le {A g τ R : ℝ} (hA : 0 ≤ A) (hg : 0 ≤ g) (hτ : 1 ≤ τ) (hR : 1 ≤ R)
    {ζ : Fin 3 → ℂ} {r V : Lp ℂ ∞ (volume : Measure R3)} {G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)}
    (hr : ‖r‖ ≤ A) (hζ : ∀ m, ‖ζ m‖ ≤ 2 * τ) (hG : ∀ m, ‖G m‖ ≤ g * τ) (hV : ‖V‖ ≤ τ) :
    hiK (√2) (√2 / (R * τ)) ζ r V G ≤ 54 * A + 12 * g + 2 := by
  set β := √2 / (R * τ) with hβ
  have hs2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ √2 := Real.sqrt_nonneg _
  have hβ0 : 0 ≤ β := by positivity
  have hτβ : τ * β ≤ √2 := by
    rw [hβ, show τ * (√2 / (R * τ)) = √2 / R by field_simp]
    exact div_le_self hs0 hR
  have hββ : β ≤ √2 := le_trans (le_mul_of_one_le_left hβ0 hτ) hτβ
  have hterm : ∀ m, ‖r‖ * (√2 + ‖ζ m‖ * β) ^ 2 + 2 * ‖G m‖ * √2 * β ≤ 18 * A + 4 * g := fun m => by
    have hzb : ‖ζ m‖ * β ≤ 2 * √2 := by
      calc ‖ζ m‖ * β ≤ 2 * τ * β := mul_le_mul_of_nonneg_right (hζ m) hβ0
        _ = 2 * (τ * β) := by ring
        _ ≤ 2 * √2 := by linarith
    have h1 : (√2 + ‖ζ m‖ * β) ^ 2 ≤ 18 := by
      have : (√2 + ‖ζ m‖ * β) ≤ 3 * √2 := by linarith
      calc _ ≤ (3 * √2) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
        _ = 18 := by rw [mul_pow, hs2]; norm_num
    have h2 : 2 * ‖G m‖ * √2 * β ≤ 4 * g := by
      calc 2 * ‖G m‖ * √2 * β ≤ 2 * (g * τ) * √2 * β := by gcongr; exact hG m
        _ = 2 * g * √2 * (τ * β) := by ring
        _ ≤ 2 * g * √2 * √2 := by gcongr
        _ = 4 * g := by rw [mul_assoc (2 * g), ← sq, hs2]; ring
    have h3 : ‖r‖ * (√2 + ‖ζ m‖ * β) ^ 2 ≤ A * 18 :=
      mul_le_mul hr h1 (sq_nonneg _) hA
    linarith
  have hV' : ‖V‖ * β ^ 2 ≤ 2 := by
    calc ‖V‖ * β ^ 2 ≤ τ * β ^ 2 := by gcongr
      _ = (τ * β) * β := by ring
      _ ≤ √2 * √2 := mul_le_mul hτβ hββ hβ0 hs0
      _ = 2 := by rw [← sq, hs2]
  unfold hiK
  rw [Fin.sum_univ_three]
  have := hterm 0; have := hterm 1; have := hterm 2
  linarith

/-- **The smallness condition** at `√δ = 1/(12C)`, `√δ' = u₀/2`, `s ≤ u₀/2`, `u₀ = 1/(12C(C+1))`. -/
theorem hsmall_of {C s : ℝ} (hC : 1 ≤ C) (hs0 : 0 ≤ s)
    (hs : s ≤ (1 / (12 * C * (C + 1))) / 2) :
    C * (3 * √((1 / (12 * C)) ^ 2) + (C + 1) * (2 * (√(((1 / (12 * C * (C + 1))) / 2) ^ 2) + s) +
      (√(((1 / (12 * C * (C + 1))) / 2) ^ 2) + s) ^ 2)) ≤ 1 / 2 := by
  have hC0 : 0 < C := by linarith
  set u0 := 1 / (12 * C * (C + 1)) with hu0
  have hu0p : 0 < u0 := by positivity
  have hu01 : u0 ≤ 1 := by
    rw [hu0, div_le_one (by positivity)]; nlinarith
  rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
  set u := u0 / 2 + s
  have hu : u ≤ u0 := by simp only [u]; linarith
  have hu0' : 0 ≤ u := by simp only [u]; linarith
  have h2 : 2 * u + u ^ 2 ≤ 3 * u0 := by nlinarith
  have e1 : C * (3 * (1 / (12 * C))) = 1 / 4 := by field_simp; ring
  have e2 : C * ((C + 1) * (3 * u0)) = 1 / 4 := by rw [hu0]; field_simp; ring
  have h3 : C * ((C + 1) * (2 * u + u ^ 2)) ≤ C * ((C + 1) * (3 * u0)) := by gcongr
  nlinarith

/-! ## Section 4: one fixed `(λ, R, C, δ, δ')` for the whole family -/

/-- `λ = e^{-4B}`. -/
def molLam (B : ℝ) : ℝ := Real.exp (-(4 * B))

/-- `g = e^{4B} B κ`, so that `‖G_T‖_∞ ≤ g T`. -/
def molGc (B : ℝ) : ℝ := Real.exp (4 * B) * (B * molKap)

/-- `C = max(max 1 (λ/8)⁻¹, 4 + 54 e^{4B} + 12 g)`. -/
def molC (B : ℝ) : ℝ := max (max 1 (molLam B / 8)⁻¹) (4 + 54 * Real.exp (4 * B) + 12 * molGc B)

/-- `u₀ = 1/(12C(C+1))`. -/
def molU (B : ℝ) : ℝ := 1 / (12 * molC B * (molC B + 1))

/-- `δ = (1/(12C))²`. -/
def molDelta (B : ℝ) : ℝ := (1 / (12 * molC B)) ^ 2

/-- `δ' = (u₀/2)²`. -/
def molDelta' (B : ℝ) : ℝ := (molU B / 2) ^ 2

/-- `D = 6 e^{4B} (Bκ)² + 1`, so `√(2 M_b) ≤ D T`. -/
def molD (B : ℝ) : ℝ := 6 * Real.exp (4 * B) * (B * molKap) ^ 2 + 1

/-- `K₀ = 3((4e^{4B} + 2g)²/(2λ) + 4e^{4B}) + 1`, so `coerK ≤ K₀ τ²`. -/
def molK0 (B : ℝ) : ℝ :=
  3 * ((4 * Real.exp (4 * B) + 2 * molGc B) ^ 2 / (2 * molLam B) + 4 * Real.exp (4 * B)) + 1

/-- `R = 5 + 8/λ + 16 K₀/λ + 2D/u₀`. -/
def molRad (B : ℝ) : ℝ := 5 + 8 / molLam B + 16 * molK0 B / molLam B + 2 * molD B / molU B

section Uniform

variable {h : R3 → ℝ} {B R₀ : ℝ}

theorem molLam_pos (B : ℝ) : 0 < molLam B := Real.exp_pos _

theorem molGc_nonneg (hB : ∀ x, |h x| ≤ B) : 0 ≤ molGc B := by
  have := B_nonneg hB; have := molKap_nonneg; unfold molGc; positivity

theorem one_le_molC (B : ℝ) : 1 ≤ molC B := (le_max_left _ _).trans (le_max_left _ _)

theorem molU_pos (B : ℝ) : 0 < molU B := by
  have := one_le_molC B; unfold molU; positivity

theorem molD_pos (hB : ∀ x, |h x| ≤ B) : 1 ≤ molD B := by
  have := B_nonneg hB; unfold molD; have : 0 ≤ 6 * Real.exp (4 * B) * (B * molKap) ^ 2 := by
    positivity
  linarith

theorem molK0_nonneg (hB : ∀ x, |h x| ≤ B) : 0 ≤ molK0 B := by
  have := molGc_nonneg hB; have := molLam_pos B; unfold molK0; positivity

theorem molRad_ge (hB : ∀ x, |h x| ≤ B) :
    5 + 8 / molLam B ≤ molRad B ∧ 16 * molK0 B / molLam B ≤ molRad B ∧
      2 * molD B / molU B ≤ molRad B := by
  have := molLam_pos B; have := molU_pos B; have := molK0_nonneg hB
  have := molD_pos hB
  have h1 : 0 ≤ 8 / molLam B := by positivity
  have h2 : 0 ≤ 16 * molK0 B / molLam B := by positivity
  have h3 : 0 ≤ 2 * molD B / molU B := by positivity
  unfold molRad
  refine ⟨by linarith, by linarith, by linarith⟩

theorem one_le_molRad (hB : ∀ x, |h x| ≤ B) : 1 ≤ molRad B := by
  have := (molRad_ge hB).1; have : 0 ≤ 8 / molLam B := (div_pos (by norm_num) (molLam_pos B)).le
  linarith

/-- **`s = √(2 M_b)/(Rτ) ≤ u₀/2`** for `T ≥ 1`, `τ ≥ T`. -/
theorem sqrt_molMb_le (hB : ∀ x, |h x| ≤ B) {T τ : ℝ} (hT : 1 ≤ T) (hTτ : T ≤ τ) :
    √(2 * molMb B T) / (molRad B * τ) ≤ molU B / 2 := by
  have hD := molD_pos hB
  have hR1 := one_le_molRad hB
  have hτ : 0 < τ := by linarith
  have hsq : √(2 * molMb B T) ≤ molD B * τ := by
    rw [Real.sqrt_le_left (by positivity)]
    have e : 2 * molMb B T = (6 * Real.exp (4 * B) * (B * molKap) ^ 2) * T ^ 2 := by
      unfold molMb; ring
    have h6 : 6 * Real.exp (4 * B) * (B * molKap) ^ 2 ≤ molD B := by unfold molD; linarith
    have hT2 : T ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ (by linarith) hTτ 2
    rw [e]
    calc _ ≤ molD B * τ ^ 2 := mul_le_mul h6 hT2 (sq_nonneg _) (by linarith)
      _ ≤ molD B * molD B * τ ^ 2 := by
          have : 0 ≤ τ ^ 2 := sq_nonneg _
          have : 0 ≤ (molD B - 1) * (molD B * τ ^ 2) := mul_nonneg (by linarith) (by positivity)
          nlinarith
      _ = (molD B * τ) ^ 2 := by ring
  have hRD := (molRad_ge hB).2.2
  have hU := molU_pos B
  calc √(2 * molMb B T) / (molRad B * τ) ≤ molD B * τ / (molRad B * τ) := by gcongr
    _ = molD B / molRad B := by field_simp
    _ ≤ molU B / 2 := by
        rw [div_le_iff₀ (by linarith)]
        rw [div_le_iff₀ hU] at hRD
        linarith

/-- **PT4f-3: one fixed set of constants.** For `γ = e^{2h}`, `|h| ≤ B`, `h = 0` off `B_{R₀}`,
the constants `λ = e^{-4B}`, `R = molRad B`, `C = molC B`, `δ = molDelta B`, `δ' = molDelta' B`
meet every scalar hypothesis of `exists_tailPackage` (`hr hRl hK hC1 hC2 hsmall`) at the
coefficients `r = molR`, `V_g = molVg`, `G = molG` and the tail bound `M_b = molMb B T`, for
every `T ≥ 1`, every `τ ∈ [T, 2T]` and every frame `F`. -/
theorem uniform_consts (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R₀ < ‖y‖ → h y = 0) {T τ : ℝ} (hT : 1 ≤ T) (hτ : τ ∈ Icc T (2 * T))
    (F : HabFrame) :
    (∀ᵐ x ∂(volume : Measure R3), molLam B - 1 ≤ (molR T (expW h) h x).re) ∧
    8 ≤ molLam B * (molRad B - 4) ∧
    16 * coerK (molLam B) (habZeta τ F) (molR T (expW h) h) (molVg T h) (molG T (expW h) h) ≤
      molLam B * (molRad B * τ) ^ 2 ∧
    max 1 (molLam B / 8)⁻¹ ≤ molC B ∧
    2 + hiK (√2) (√2 / (molRad B * τ)) (habZeta τ F) (molR T (expW h) h) (molVg T h)
      (molG T (expW h) h) ≤ molC B ∧
    molC B * (3 * √(molDelta B) + (molC B + 1) * (2 * (√(molDelta' B) +
      √(2 * molMb B T) / (molRad B * τ)) + (√(molDelta' B) +
      √(2 * molMb B T) / (molRad B * τ)) ^ 2)) ≤ 1 / 2 := by
  obtain ⟨hTτ, hτ2⟩ := hτ
  have hτ1 : 1 ≤ τ := hT.trans hTτ
  have hlam := molLam_pos B
  have hA := one_le_expB hB
  have hg := molGc_nonneg hB
  have hR1 := one_le_molRad hB
  have hr := norm_molR_le T hh hB hR
  have hζ := norm_habZeta_le (by linarith : (0 : ℝ) ≤ τ) F
  have hG : ∀ m, ‖molG T (expW h) h m‖ ≤ molGc B * τ := fun m => by
    have := norm_molG_le hT hh hB hR m
    calc _ ≤ Real.exp (4 * B) * (B * molKap * T) := this
      _ = molGc B * T := by unfold molGc; ring
      _ ≤ molGc B * τ := mul_le_mul_of_nonneg_left hTτ hg
  have hV : ‖molVg T h‖ ≤ τ := (norm_molVg_le (by linarith) hh).trans hTτ
  refine ⟨re_molR_ge T hh hB hR, ?_, ?_, le_max_left _ _, ?_, ?_⟩
  · have h5 := (molRad_ge hB).1
    have : molLam B * (8 / molLam B) = 8 := by field_simp
    nlinarith
  · have hc := coerK_le hlam (by linarith) hτ1 hr hζ hG hV
    have hK := (molRad_ge hB).2.1
    rw [div_le_iff₀ hlam] at hK
    have hRR : molRad B ≤ molRad B ^ 2 := by nlinarith
    have h0 := molK0_nonneg hB
    calc 16 * coerK _ _ _ _ _ ≤ 16 * (τ ^ 2 * molK0 B) := by unfold molK0; linarith
      _ ≤ molLam B * molRad B ^ 2 * τ ^ 2 := by
          have : 16 * molK0 B ≤ molLam B * molRad B ^ 2 := by nlinarith
          have : 0 ≤ τ ^ 2 := sq_nonneg _
          nlinarith
      _ = molLam B * (molRad B * τ) ^ 2 := by ring
  · have := hiK_le (by linarith) hg hτ1 hR1 hr hζ hG hV
    calc _ ≤ 2 + (54 * Real.exp (4 * B) + 12 * molGc B + 2) := by linarith
      _ = 4 + 54 * Real.exp (4 * B) + 12 * molGc B := by ring
      _ ≤ molC B := le_max_right _ _
  · have hs0 : 0 ≤ √(2 * molMb B T) / (molRad B * τ) := by
      have : 0 < molRad B * τ := by positivity
      positivity
    have := hsmall_of (one_le_molC B) hs0 (by
      have := sqrt_molMb_le hB hT hTτ
      unfold molU at this; exact this)
    unfold molDelta molDelta'
    unfold molU
    exact this

end Uniform

/-! ## Section 5: the tail package of the mollified family at the fixed constants -/

/-- **PT4f-3.** For `γ = e^{2h}` (`|h| ≤ B`, `h = 0` off `B_{R₀}`, `h ∈ L²`), `T ≥ 1`,
`τ ∈ [T, 2T]`, any frame and any realisation bundle `P` with `|η| ≤ 1`: the three low-piece
Bessel bounds (b5) at `(molR, molVg, molG)` give a tail package at the fixed constants
`R = molRad B`, `δ = molDelta B`, `δ' = molDelta' B`, `C = molC B`, for the split
`V_T = molVg + (molV − molVg)` with `V_b = molVb`, `M_b = molMb B T`. -/
theorem exists_tailPackage_mol {h : R3 → ℝ} {B R₀ : ℝ} (hh : MemLp h 2 volume)
    (hB : ∀ x, |h x| ≤ B) (hR : ∀ y, R₀ < ‖y‖ → h y = 0) {T τ : ℝ} (hT : 1 ≤ T)
    (hτ : τ ∈ Icc T (2 * T)) (hτ0 : 0 < τ) {F : HabFrame} (P : PieceData τ F)
    (hη1 : ∀ x, |P.η x| ≤ 1)
    {M₁ M₂ M₃ : ℝ}
    (h₁ : BesselBound (lowCut τ (molRad B) *
      opT hτ0.ne' F (formR (habZeta τ F) (molR T (expW h) h)
        (molVg T h) (molG T (expW h) h) P.Lφ P.Ld) * highCut τ (molRad B)) M₁)
    (h₂ : BesselBound (highCut τ (molRad B) *
      opT hτ0.ne' F (formR (habZeta τ F) (molR T (expW h) h)
        (molVg T h) (molG T (expW h) h) P.Lφ P.Ld) * lowCut τ (molRad B)) M₂)
    (h₃ : BesselBound (lowCut τ (molRad B) *
      (opT hτ0.ne' F (formR (habZeta τ F) (molR T (expW h) h)
        (molVg T h) (molG T (expW h) h) P.Lφ P.Ld) -
        opT0L hτ0.ne' F) * lowCut τ (molRad B)) M₃) :
    ∃ Fr W : L2 →L[ℂ] L2,
      TailPackage hτ0 (molRad B) P (molR T (expW h) h)
        (molVg T h) (molV T (expW h) h - molVg T h) (molG T (expW h) h)
        (measurable_molVb T hh B) (molVb_le hT hh hB) (molDelta B) (molDelta' B) (molC B)
        (M₁ + M₂ + M₃) Fr W := by
  obtain ⟨hr, hRl, hK, hC1, hC2, hsmall⟩ := uniform_consts hh hB hR hT hτ F
  have hR4 : 4 ≤ molRad B := by
    have := (molRad_ge hB).1; have : 0 ≤ 8 / molLam B := (div_pos (by norm_num) (molLam_pos B)).le
    linarith
  have hlam1 : molLam B ≤ 2 := by
    have : molLam B ≤ 1 := Real.exp_le_one_iff.2 (by linarith [B_nonneg hB])
    linarith
  have hδ : 0 < molDelta B := by have := one_le_molC B; unfold molDelta; positivity
  have hδ' : 0 < molDelta' B := by have := molU_pos B; unfold molDelta'; positivity
  exact exists_tailPackage _ hR4 P hη1 _ _ _ _ (molLam_pos B) hlam1 hr hRl hK h₁ h₂ h₃
    (measurable_molVb T hh B) (molVb_le hT hh hB) (molVb_nonneg T hh B)
    (integrable_molVb hT hh hB hR) (molVt_ae hT hh hB hR) hδ hδ' hC1 hC2 hsmall

end MathlibExt.Analysis.Scattering.W12UniformConstants3D
