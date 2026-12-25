/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12PairingExpand3D
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# The mollified cutoff family `χ_T = e^{-H_T}` (RC1 rung R3m)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, Section 3: for a conductivity `γ = e^{2h}` one takes
`H_T = ρ_ε ⋆ h` with an EVEN mollifier `ρ_ε` at scale `ε = 1/T`, the cutoff `χ_T = e^{-H_T}`, and
the Definition 2.2 coefficients `r_T = γχ_T² - 1`, `V_T = γ|∇χ_T|²`, `G_T = -γχ_T∇χ_T`.

This file fixes that family once, for both RC1 threads (the trace-decay producer uses it for
(3.6), the capstone consumer for the response operators `Q_T`).

* `molEps T = 1 / max T 1` (so `= 1/T` for `T ≥ 1`), `molKer T` = the normed `ContDiffBump`
  with radii `ε/2 < ε`: smooth, `≥ 0`, mass `1`, support `ball 0 ε`, **even** (`molKer_neg`), and
  `molKer T x = ε⁻³ molKer 1 (ε⁻¹ x)` (`molKer_eq_scale`).
* **Zero first moment** (`integral_molKer_smul_eq_zero`, `integral_inner_mul_molKer_eq_zero`):
  `∫ ρ_ε(y) y dy = 0`, from evenness alone (`integral_smul_self_eq_zero_of_even`).
* `molH T h = ρ_ε ⋆ h` (`molH_apply : molH T h x = ∫ ρ_ε(y) h(x - y) dy`): smooth for locally
  integrable `h`, vanishes for `‖x‖ > R + ε` when `h` vanishes off `closedBall 0 R`.
* `molChi T h = exp (-molH T h)`: smooth, positive, `= 1` and with zero gradient far out, and an
  `IsCut` for some bound (`exists_isCut_molChi`).
* The `L^∞` coefficients `molR, molV, molG` (`Lp ℂ ∞`), a.e. equal to `coefR/coefV/coefG γ χ_T`
  for bounded measurable `γ` (`molCoef_ae`, the `hcoef` hypothesis of `compression_eq_W12`), and
  all three coefficients vanish for `‖x‖ > R + ε` when `γ = 1`, `h = 0` there (`coef_eq_zero_of_far`).

The limits (3.5) are a separate file.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12MollifiedFamily3D

open MeasureTheory Filter Topology Metric Set
open scoped RealInnerProductSpace ENNReal
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxCutoffMul3D
open MathlibExt.Analysis.Scattering.W12PairingExpand3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D (unitE)

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: the scale and the even mollifier -/

/-- The mollification scale `ε_T = 1 / max T 1` (`= 1/T` once `T ≥ 1`). -/
def molEps (T : ℝ) : ℝ := (max T 1)⁻¹

theorem molEps_pos (T : ℝ) : 0 < molEps T :=
  inv_pos.2 (lt_of_lt_of_le one_pos (le_max_right _ _))

theorem molEps_eq (T : ℝ) (hT : 1 ≤ T) : molEps T = T⁻¹ := by
  rw [molEps, max_eq_left hT]

theorem molEps_one : molEps 1 = 1 := by simp [molEps]

theorem tendsto_molEps : Tendsto molEps atTop (𝓝 0) := by
  have : Tendsto (fun T : ℝ => (max T 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (le_max_left · 1) tendsto_id)
  exact this

/-- The bump with radii `ε/2 < ε`, `ε = molEps T`. -/
def molBump (T : ℝ) : ContDiffBump (0 : R3) where
  rIn := molEps T / 2
  rOut := molEps T
  rIn_pos := half_pos (molEps_pos T)
  rIn_lt_rOut := half_lt_self (molEps_pos T)

/-- **The mollifier** `ρ_ε`, `ε = molEps T`: the normed bump (mass one). -/
def molKer (T : ℝ) : R3 → ℝ := (molBump T).normed volume

theorem molKer_nonneg (T : ℝ) (x : R3) : 0 ≤ molKer T x := (molBump T).nonneg_normed x

theorem integral_molKer (T : ℝ) : ∫ x, molKer T x = 1 := (molBump T).integral_normed

theorem contDiff_molKer (T : ℝ) {n : ℕ∞} : ContDiff ℝ n (molKer T) := (molBump T).contDiff_normed

theorem hasCompactSupport_molKer (T : ℝ) : HasCompactSupport (molKer T) :=
  (molBump T).hasCompactSupport_normed

theorem integrable_molKer (T : ℝ) : Integrable (molKer T) := (molBump T).integrable_normed

theorem support_molKer (T : ℝ) : Function.support (molKer T) = ball 0 (molEps T) :=
  (molBump T).support_normed_eq

theorem molKer_eq_zero_of_le (T : ℝ) {x : R3} (hx : molEps T ≤ ‖x‖) : molKer T x = 0 := by
  by_contra h
  have : x ∈ Function.support (molKer T) := h
  rw [support_molKer, mem_ball_zero_iff] at this
  linarith

/-- **`ρ_ε` is even.** -/
theorem molKer_neg (T : ℝ) (x : R3) : molKer T (-x) = molKer T x := (molBump T).normed_neg x

/-- The unnormed bump at scale `ε` is the unit-scale bump at `ε⁻¹ x`. -/
theorem molBump_apply_eq (T : ℝ) (x : R3) : molBump T x = molBump 1 ((molEps T)⁻¹ • x) := by
  rw [ContDiffBump.apply, ContDiffBump.apply]
  have h1 : (molBump T).rOut / (molBump T).rIn = (molBump 1).rOut / (molBump 1).rIn := by
    simp only [molBump, molEps_one]
    field_simp [(molEps_pos T).ne']
  rw [h1]
  congr 1
  simp only [molBump, molEps_one, sub_zero, smul_smul]
  congr 1
  field_simp [(molEps_pos T).ne']

/-- **Scaling**: `ρ_ε(x) = ε⁻³ ρ₁(ε⁻¹ x)` with `ρ₁ = molKer 1`. -/
theorem molKer_eq_scale (T : ℝ) (x : R3) :
    molKer T x = (molEps T)⁻¹ ^ 3 * molKer 1 ((molEps T)⁻¹ • x) := by
  have hε := molEps_pos T
  have hI : ∫ y, (molBump T) y = molEps T ^ 3 * ∫ y, (molBump 1) y := by
    have := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure R3) (fun y => (molBump 1) y) hε.le
    simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at this
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun y => molBump_apply_eq T y)
  simp only [molKer, ContDiffBump.normed_def, hI, molBump_apply_eq T x]
  have h0 : (∫ y, (molBump 1) y) ≠ 0 := (ContDiffBump.integral_pos (f := molBump 1)).ne'
  field_simp

/-! ## Section 2: the zero first moment -/

/-- **Zero first moment of an even function**: `∫ f(x) x dx = 0` when `f(-x) = f(x)`.
No integrability is needed (a non-integrable integrand has integral `0` on both sides). -/
theorem integral_smul_self_eq_zero_of_even {f : R3 → ℝ} (hf : ∀ x, f (-x) = f x) :
    ∫ x, f x • x = 0 := by
  have h : ∫ x, f x • x = -∫ x, f x • x := by
    calc ∫ x, f x • x = ∫ x, f (-x) • (-x) := (integral_neg_eq_self (fun x => f x • x) volume).symm
      _ = ∫ x, -(f x • x) := by simp only [hf, smul_neg]
      _ = -∫ x, f x • x := integral_neg _
  have : (2 : ℝ) • ∫ x, f x • x = 0 := by rw [two_smul]; nth_rw 1 [h]; exact neg_add_cancel _
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero

/-- The scalar form: `∫ ⟪v, x⟫ f(x) dx = 0` for even `f`. -/
theorem integral_inner_mul_eq_zero_of_even {f : R3 → ℝ} (hf : ∀ x, f (-x) = f x) (v : R3) :
    ∫ x, ⟪v, x⟫ * f x = 0 := by
  have h : ∫ x, ⟪v, x⟫ * f x = -∫ x, ⟪v, x⟫ * f x := by
    calc ∫ x, ⟪v, x⟫ * f x = ∫ x, ⟪v, -x⟫ * f (-x) :=
          (integral_neg_eq_self (fun x => ⟪v, x⟫ * f x) volume).symm
      _ = ∫ x, -(⟪v, x⟫ * f x) := by simp only [hf, inner_neg_right, neg_mul]
      _ = -∫ x, ⟪v, x⟫ * f x := integral_neg _
  linarith

/-- **The even mollifier has zero first moment**: `∫ ρ_ε(y) y dy = 0` (used for (3.6)). -/
theorem integral_molKer_smul_eq_zero (T : ℝ) : ∫ y, molKer T y • y = 0 :=
  integral_smul_self_eq_zero_of_even (molKer_neg T)

theorem integral_inner_mul_molKer_eq_zero (T : ℝ) (v : R3) : ∫ y, ⟪v, y⟫ * molKer T y = 0 :=
  integral_inner_mul_eq_zero_of_even (molKer_neg T) v

/-! ## Section 3: the mollified log-conductivity `H_T = ρ_ε ⋆ h` -/

/-- `H_T = ρ_ε ⋆ h`. -/
def molH (T : ℝ) (h : R3 → ℝ) : R3 → ℝ :=
  convolution (molKer T) h (ContinuousLinearMap.lsmul ℝ ℝ) volume

theorem molH_apply (T : ℝ) (h : R3 → ℝ) (x : R3) :
    molH T h x = ∫ y, molKer T y * h (x - y) := by
  simp [molH, convolution_def]

theorem contDiff_molH (T : ℝ) {h : R3 → ℝ} (hh : LocallyIntegrable h) {n : ℕ∞} :
    ContDiff ℝ n (molH T h) :=
  (hasCompactSupport_molKer T).contDiff_convolution_left _ (contDiff_molKer T) hh

/-- If `h = 0` off `closedBall 0 R`, then `H_T(x) = 0` for `‖x‖ > R + ε`. -/
theorem molH_eq_zero_of_far (T : ℝ) {h : R3 → ℝ} {R : ℝ} (hR : ∀ y, R < ‖y‖ → h y = 0)
    {x : R3} (hx : R + molEps T < ‖x‖) : molH T h x = 0 := by
  rw [molH_apply]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : molEps T ≤ ‖y‖
  · simp [molKer_eq_zero_of_le T hy]
  · have : R < ‖x - y‖ := by
      have := norm_sub_norm_le x y
      linarith [not_le.1 hy]
    simp [hR _ this]

theorem molH_eventually_zero_of_far (T : ℝ) {h : R3 → ℝ} {R : ℝ} (hR : ∀ y, R < ‖y‖ → h y = 0)
    {x : R3} (hx : R + molEps T < ‖x‖) : molH T h =ᶠ[𝓝 x] fun _ => 0 := by
  have hopen : IsOpen {z : R3 | R + molEps T < ‖z‖} := isOpen_lt continuous_const continuous_norm
  filter_upwards [hopen.mem_nhds hx] with z hz using molH_eq_zero_of_far T hR hz

theorem hasCompactSupport_molH (T : ℝ) {h : R3 → ℝ} {R : ℝ} (hR : ∀ y, R < ‖y‖ → h y = 0) :
    HasCompactSupport (molH T h) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : R3) (R + molEps T)) fun x hx => ?_
  rw [mem_closedBall_zero_iff, not_le] at hx
  exact molH_eq_zero_of_far T hR hx

/-! ## Section 4: the cutoff `χ_T = e^{-H_T}` -/

/-- `χ_T = exp(-H_T)`. -/
def molChi (T : ℝ) (h : R3 → ℝ) : R3 → ℝ := fun x => Real.exp (-molH T h x)

theorem molChi_pos (T : ℝ) (h : R3 → ℝ) (x : R3) : 0 < molChi T h x := Real.exp_pos _

theorem contDiff_molChi (T : ℝ) {h : R3 → ℝ} (hh : LocallyIntegrable h) {n : ℕ∞} :
    ContDiff ℝ n (molChi T h) :=
  Real.contDiff_exp.comp (contDiff_molH T hh).neg

theorem molChi_eq_one_of_far (T : ℝ) {h : R3 → ℝ} {R : ℝ} (hR : ∀ y, R < ‖y‖ → h y = 0)
    {x : R3} (hx : R + molEps T < ‖x‖) : molChi T h x = 1 := by
  simp [molChi, molH_eq_zero_of_far T hR hx]

theorem fderiv_molChi_eq_zero_of_far (T : ℝ) {h : R3 → ℝ} {R : ℝ} (hR : ∀ y, R < ‖y‖ → h y = 0)
    {x : R3} (hx : R + molEps T < ‖x‖) : fderiv ℝ (molChi T h) x = 0 := by
  have hev : molChi T h =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [molH_eventually_zero_of_far T hR hx] with z hz
    simp [molChi, hz]
  rw [hev.fderiv_eq]
  exact fderiv_const_apply _

/-- **`χ_T` is an admissible cutoff** (`IsCut`, for some bound `M`). -/
theorem exists_isCut_molChi (T : ℝ) {h : R3 → ℝ} (hh : LocallyIntegrable h) {R : ℝ}
    (hR : ∀ y, R < ‖y‖ → h y = 0) : ∃ M, IsCut (molChi T h) M := by
  have hc : ContDiff ℝ 2 (molChi T h) := contDiff_molChi T hh
  -- `χ_T - 1` and `∇χ_T` are continuous with compact support
  have hs1 : HasCompactSupport (fun x => molChi T h x - 1) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : R3) (R + molEps T)) fun x hx => ?_
    rw [mem_closedBall_zero_iff, not_le] at hx
    simp [molChi_eq_one_of_far T hR hx]
  have hs2 : HasCompactSupport (fderiv ℝ (molChi T h)) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : R3) (R + molEps T)) fun x hx => ?_
    rw [mem_closedBall_zero_iff, not_le] at hx
    exact fderiv_molChi_eq_zero_of_far T hR hx
  obtain ⟨C1, hC1⟩ := (hc.continuous.sub continuous_const).bounded_above_of_compact_support hs1
  obtain ⟨C2, hC2⟩ := (hc.continuous_fderiv (by norm_num)).bounded_above_of_compact_support hs2
  refine ⟨max (C1 + 1) (max C2 0), ⟨hc, le_max_of_le_right (le_max_right _ _), fun x => ?_,
    fun x j => ?_⟩⟩
  · have := hC1 x
    rw [Pi.sub_apply, Real.norm_eq_abs] at this
    have h' : |molChi T h x| ≤ |molChi T h x - 1| + 1 := by
      calc |molChi T h x| = |(molChi T h x - 1) + 1| := by ring_nf
        _ ≤ |molChi T h x - 1| + |(1 : ℝ)| := abs_add_le _ _
        _ = _ := by simp
    exact le_max_of_le_left (by linarith)
  · have hg : |gradVec (molChi T h) x j| ≤ ‖fderiv ℝ (molChi T h) x‖ := by
      simp only [gradVec]
      calc |fderiv ℝ (molChi T h) x (EuclideanSpace.single j 1)|
          ≤ ‖fderiv ℝ (molChi T h) x‖ * ‖(EuclideanSpace.single j (1 : ℝ) : R3)‖ :=
            (fderiv ℝ (molChi T h) x).le_opNorm _
        _ = _ := by simp
    exact le_max_of_le_right (le_max_of_le_left (hg.trans (hC2 x)))

/-! ## Section 5: the Definition 2.2 coefficients of `(γ, χ_T)` -/

/-- **Far field**: if `γ = 1` and `h = 0` off `closedBall 0 R`, all three coefficients of
`(γ, χ_T)` vanish for `‖x‖ > R + ε` (so two media with this property satisfy `hout`). -/
theorem coef_eq_zero_of_far (T : ℝ) {γ h : R3 → ℝ} {R : ℝ} (hγ : ∀ y, R < ‖y‖ → γ y = 1)
    (hR : ∀ y, R < ‖y‖ → h y = 0) {x : R3} (hx : R + molEps T < ‖x‖) :
    coefR γ (molChi T h) x = 0 ∧ coefV γ (molChi T h) x = 0 ∧
      ∀ m, coefG γ (molChi T h) m x = 0 := by
  have hxR : R < ‖x‖ := by linarith [molEps_pos T]
  have h1 := molChi_eq_one_of_far T hR hx
  have h2 := fderiv_molChi_eq_zero_of_far T hR hx
  refine ⟨?_, ?_, fun m => ?_⟩ <;> simp [coefR, coefV, coefG, hγ x hxR, h1, h2]

/-- The coefficients of a measurable bounded `γ` with an `IsCut` cutoff are in `L^∞`. -/
theorem memLp_coef {γ χ : R3 → ℝ} {C M : ℝ} (hγm : AEStronglyMeasurable γ volume)
    (hγb : ∀ᵐ x ∂(volume : Measure R3), |γ x| ≤ C) (hc : IsCut χ M) :
    MemLp (coefR γ χ) ∞ volume ∧ MemLp (coefV γ χ) ∞ volume ∧
      ∀ m, MemLp (coefG γ χ m) ∞ volume := by
  have hχ := hc.smooth.continuous
  have hd : ∀ m : Fin 3, Continuous fun x => fderiv ℝ χ x (unitE m) := fun m =>
    (hc.smooth.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hgv : ∀ m x, fderiv ℝ χ x (unitE m) = gradVec χ x m := fun m x => rfl
  have hM := hc.nonneg
  refine ⟨?_, ?_, fun m => ?_⟩
  · refine memLp_top_of_bound (Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((hγm.mul (hχ.pow 2).aestronglyMeasurable).sub aestronglyMeasurable_const))
      (|C| * M ^ 2 + 1) ?_
    filter_upwards [hγb] with x hx
    simp only [coefR, Complex.norm_real, Real.norm_eq_abs]
    have hb := hc.bound x
    have hs : |γ x * χ x ^ 2 - 1| ≤ |γ x * χ x ^ 2| + 1 := by
      have := abs_sub (γ x * χ x ^ 2) 1
      simpa only [abs_one] using this
    have hb2 : |χ x| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
    have hm : |γ x * χ x ^ 2| ≤ |C| * M ^ 2 := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (hx.trans (le_abs_self C)) hb2 (by positivity) (abs_nonneg _)
    linarith
  · refine memLp_top_of_bound (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hγm.mul (continuous_finsetSum _ fun m _ => (hd m).pow 2).aestronglyMeasurable))
      (|C| * (3 * M ^ 2)) ?_
    filter_upwards [hγb] with x hx
    simp only [coefV, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hs : |∑ m, (fderiv ℝ χ x (unitE m)) ^ 2| ≤ 3 * M ^ 2 := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun m _ => sq_nonneg _)]
      calc ∑ m, (fderiv ℝ χ x (unitE m)) ^ 2 ≤ ∑ _m : Fin 3, M ^ 2 := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [hgv]
            exact sq_le_sq' (abs_le.1 (hc.gbound x m)).1 (abs_le.1 (hc.gbound x m)).2
        _ = 3 * M ^ 2 := by simp
    exact mul_le_mul (hx.trans (le_abs_self C)) hs (abs_nonneg _) (abs_nonneg _)
  · refine memLp_top_of_bound (Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((hγm.mul hχ.aestronglyMeasurable).mul (hd m).aestronglyMeasurable).neg)
      (|C| * M * M) ?_
    filter_upwards [hγb] with x hx
    simp only [coefG, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul, hgv]
    exact mul_le_mul (mul_le_mul (hx.trans (le_abs_self C)) (hc.bound x) (abs_nonneg _)
      (abs_nonneg _)) (hc.gbound x m) (abs_nonneg _) (by positivity)

/-- `L^∞` version of a function (the zero class if it is not in `L^∞`). -/
noncomputable def toLinf (f : R3 → ℂ) : Lp ℂ ∞ (volume : Measure R3) :=
  open Classical in if hf : MemLp f ∞ volume then hf.toLp f else 0

theorem toLinf_ae {f : R3 → ℂ} (hf : MemLp f ∞ volume) : (toLinf f : R3 → ℂ) =ᵐ[volume] f := by
  simp only [toLinf, hf, dite_true]
  exact hf.coeFn_toLp

/-- `r_T = γχ_T² - 1` in `L^∞`. -/
noncomputable def molR (T : ℝ) (γ h : R3 → ℝ) : Lp ℂ ∞ (volume : Measure R3) :=
  toLinf (coefR γ (molChi T h))

/-- `V_T = γ|∇χ_T|²` in `L^∞`. -/
noncomputable def molV (T : ℝ) (γ h : R3 → ℝ) : Lp ℂ ∞ (volume : Measure R3) :=
  toLinf (coefV γ (molChi T h))

/-- `G_T = -γχ_T∇χ_T` in `L^∞`. -/
noncomputable def molG (T : ℝ) (γ h : R3 → ℝ) (m : Fin 3) : Lp ℂ ∞ (volume : Measure R3) :=
  toLinf (coefG γ (molChi T h) m)

/-- **The `hcoef` hypothesis** for the family: the `L^∞` coefficients are a.e. those of
Definition 2.2 at `(γ, χ_T)`, for measurable bounded `γ` and locally integrable `h` vanishing off
a ball. -/
theorem molCoef_ae (T : ℝ) {γ h : R3 → ℝ} {C R : ℝ} (hγm : AEStronglyMeasurable γ volume)
    (hγb : ∀ᵐ x ∂(volume : Measure R3), |γ x| ≤ C) (hh : LocallyIntegrable h)
    (hR : ∀ y, R < ‖y‖ → h y = 0) :
    ∀ᵐ x ∂(volume : Measure R3), molR T γ h x = coefR γ (molChi T h) x ∧
      molV T γ h x = coefV γ (molChi T h) x ∧ ∀ m, molG T γ h m x = coefG γ (molChi T h) m x := by
  obtain ⟨M, hc⟩ := exists_isCut_molChi T hh hR
  obtain ⟨h1, h2, h3⟩ := memLp_coef hγm hγb hc
  have h3' : ∀ᵐ x ∂(volume : Measure R3), ∀ m, molG T γ h m x = coefG γ (molChi T h) m x :=
    ae_all_iff.2 fun m => toLinf_ae (h3 m)
  filter_upwards [toLinf_ae h1, toLinf_ae h2, h3'] with x a b c
  exact ⟨a, b, c⟩

end MathlibExt.Analysis.Scattering.W12MollifiedFamily3D
