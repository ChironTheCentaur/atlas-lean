/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12MollifiedLimits3D

/-!
# The smoothing rate `‖h − ρ_ε ⋆ h‖₂ = o(ε)` for `h ∈ W^{1,2}(ℝ³)` (RC1)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, line 999 (inside the proof of Lemma 3.2): for
`h ∈ L²(ℝ³)` with weak gradient `a ∈ L²`, and the even mollifier `ρ_ε = molKer T`,
`ε = molEps T = 1/T`,

* `tendsto_sq_mul_integral_sq_sub_molH`: `T² ∫ (h − ρ_ε ⋆ h)² → 0`.

Route (no Minkowski or Young inequality is needed):

1. `sq_integral_mul_le`: Jensen `(∫ w f)² ≤ ∫ w f²` for a probability weight `w`.
2. `sub_sub_fderiv_eq_integral`: FTC along segments,
   `u x − u (x − y) − Du(x) y = ∫₀¹ (Du(x − t y) − Du(x)) y dt` for `u ∈ C¹`.
3. `lintegral_sq_sub_molH_le`: for `u ∈ C¹`, the zero first moment of `ρ_ε`, Jensen twice and
   Tonelli give `∫ (u − ρ_ε ⋆ u)² ≤ ε² sup_{|z| ≤ ε} ∫ ‖Du(· − z) − Du‖²`.
4. `exists_translate_sq_le`: continuity of translation in `L²` (compactly supported continuous
   approximant, uniform continuity).
5. Assembly: apply 3 to `u = H_s = ρ_s ⋆ h` (smooth, `∂_m H_s = ρ_s ⋆ a_m`), split
   `Du_s(· − z) − Du_s` through `a`, and let `s → ∞`, then `T → ∞`.

The hypotheses `hB` (boundedness) and `hR` (support) are not used; they are kept so that the
statement matches the consumer's call.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12MollifiedRate3D

open MeasureTheory Filter Set Metric Topology
open scoped ENNReal _root_.InnerProductSpace

open MathlibExt.Analysis.Scattering.W12MollifiedFamily3D
open MathlibExt.Analysis.Scattering.W12MollifiedL2Limit3D
open MathlibExt.Analysis.Scattering.W12MollifiedGrad3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: Jensen for a probability weight -/

/-- **Jensen / Cauchy–Schwarz**: `(∫ w f)² ≤ ∫ w f²` when `w ≥ 0` and `∫ w = 1`. -/
theorem sq_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {w f : α → ℝ}
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∫ a, w a ∂μ = 1) (hw : Integrable w μ)
    (hwf : Integrable (fun a => w a * f a) μ) (hwf2 : Integrable (fun a => w a * f a ^ 2) μ) :
    (∫ a, w a * f a ∂μ) ^ 2 ≤ ∫ a, w a * f a ^ 2 ∂μ := by
  set c := ∫ a, w a * f a ∂μ with hc
  have hnn : 0 ≤ ∫ a, w a * (f a - c) ^ 2 ∂μ :=
    integral_nonneg fun a => mul_nonneg (hw0 a) (sq_nonneg _)
  have hexp : (fun a => w a * (f a - c) ^ 2) =
      fun a => (w a * f a ^ 2 - (2 * c) * (w a * f a)) + c ^ 2 * w a := by
    funext a; ring
  have i1 : Integrable (fun a => w a * f a ^ 2 - (2 * c) * (w a * f a)) μ :=
    hwf2.sub (hwf.const_mul _)
  rw [hexp, integral_add i1 (hw.const_mul _),
    integral_sub hwf2 (hwf.const_mul _), integral_const_mul, integral_const_mul, hw1,
    ← hc] at hnn
  nlinarith

/-! ## Section 2: the fundamental theorem of calculus along a segment -/

/-- `u x − u (x − y) − Du(x) y = ∫₀¹ (Du(x − t y) y − Du(x) y) dt` for `u ∈ C¹`. -/
theorem sub_sub_fderiv_eq_integral {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) (x y : R3) :
    u x - u (x - y) - fderiv ℝ u x y =
      ∫ t in (0 : ℝ)..1, (fderiv ℝ u (x - t • y) y - fderiv ℝ u x y) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => u (x - s • y))
      (-(fderiv ℝ u (x - t • y) y)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => x - s • y) (-y) t := by
      simpa using ((hasDerivAt_id t).smul_const y).const_sub x
    have h2 := ((hu.differentiable one_ne_zero) (x - t • y)).hasFDerivAt.comp_hasDerivAt t h1
    exact h2.congr_deriv (by simp)
  have hc : Continuous fun t : ℝ => fderiv ℝ u (x - t • y) y :=
    ((hu.continuous_fderiv one_ne_zero).comp
      (continuous_const.sub (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.neg.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_neg] at hFTC
  simp only [one_smul, zero_smul, sub_zero] at hFTC
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable 0 1) intervalIntegrable_const,
    intervalIntegral.integral_const]
  simp only [sub_zero, one_smul]
  linarith

/-! ## Section 3: the estimate for a `C¹` function -/

theorem integrable_molKer_mul (T : ℝ) {φ : R3 → ℝ} (hφ : Continuous φ) :
    Integrable fun y => molKer T y * φ y :=
  ((continuous_molKer T).mul hφ).integrable_of_hasCompactSupport
    (hasCompactSupport_molKer T).mul_right

theorem integrable_molKer_smul (T : ℝ) : Integrable fun y : R3 => molKer T y • y :=
  ((continuous_molKer T).smul continuous_id).integrable_of_hasCompactSupport
    (hasCompactSupport_molKer T).smul_right

theorem norm_lt_of_molKer_ne_zero (T : ℝ) {y : R3} (hy : molKer T y ≠ 0) : ‖y‖ < molEps T :=
  not_le.1 fun h => hy (molKer_eq_zero_of_le T h)

/-- `u − ρ_ε ⋆ u = ∫ ρ_ε(y) (u x − u (x − y) − Du(x) y) dy`, by `∫ ρ_ε = 1` and the zero first
moment of `ρ_ε`. -/
theorem sub_molH_eq_integral {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) (T : ℝ) (x : R3) :
    u x - molH T u x = ∫ y, molKer T y * (u x - u (x - y) - fderiv ℝ u x y) := by
  have hcu : Continuous u := hu.continuous
  have i1 : Integrable fun y => molKer T y * u x := (integrable_molKer T).mul_const _
  have i2 : Integrable fun y => molKer T y * u (x - y) :=
    integrable_molKer_mul T (hcu.comp (continuous_const.sub continuous_id))
  have i3 : Integrable fun y => molKer T y * fderiv ℝ u x y :=
    integrable_molKer_mul T (fderiv ℝ u x).continuous
  have h0 : ∫ y, molKer T y * fderiv ℝ u x y = 0 := by
    have := (fderiv ℝ u x).integral_comp_comm (integrable_molKer_smul T)
    simp only [map_smul, smul_eq_mul, integral_molKer_smul_eq_zero, map_zero] at this
    exact this
  have e : (fun y => molKer T y * (u x - u (x - y) - fderiv ℝ u x y)) =
      fun y => (molKer T y * u x - molKer T y * u (x - y)) - molKer T y * fderiv ℝ u x y := by
    funext y; ring
  have i12 : Integrable fun y => molKer T y * u x - molKer T y * u (x - y) := i1.sub i2
  rw [e, integral_sub i12 i3, integral_sub i1 i2, h0, integral_mul_const,
    integral_molKer, molH_apply]
  ring

/-- `(u x − u (x − y) − Du(x) y)² ≤ ‖y‖² ∫₀¹ ‖Du(x − t y) − Du(x)‖² dt`. -/
theorem ofReal_sq_sub_sub_fderiv_le {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) (x y : R3) :
    ENNReal.ofReal ((u x - u (x - y) - fderiv ℝ u x y) ^ 2) ≤
      ENNReal.ofReal (‖y‖ ^ 2) * ∫⁻ t in Ioc (0 : ℝ) 1,
        ENNReal.ofReal (‖fderiv ℝ u (x - t • y) - fderiv ℝ u x‖ ^ 2) := by
  have hD : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have hp : Continuous fun t : ℝ => x - t • y :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hgc : Continuous fun t : ℝ => fderiv ℝ u (x - t • y) y - fderiv ℝ u x y :=
    ((hD.comp hp).clm_apply continuous_const).sub continuous_const
  have hKc : Continuous fun t : ℝ => ‖fderiv ℝ u (x - t • y) - fderiv ℝ u x‖ ^ 2 :=
    ((hD.comp hp).sub continuous_const).norm.pow 2
  have hgc2 : Continuous fun t : ℝ => (fderiv ℝ u (x - t • y) y - fderiv ℝ u x y) ^ 2 :=
    hgc.pow 2
  have hint : ∀ {φ : ℝ → ℝ}, Continuous φ → Integrable φ (volume.restrict (Ioc (0 : ℝ) 1)) :=
    fun hφ => (hφ.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  have hμ1 : ∫ _t in Ioc (0 : ℝ) 1, (1 : ℝ) = 1 := by simp
  have hJ := sq_integral_mul_le (μ := volume.restrict (Ioc (0 : ℝ) 1)) (w := fun _ => (1 : ℝ))
    (f := fun t => fderiv ℝ u (x - t • y) y - fderiv ℝ u x y) (fun _ => zero_le_one) hμ1
    (integrable_const _) (by simpa using hint hgc) (by simpa using hint hgc2)
  simp only [one_mul] at hJ
  have hgK : ∀ t : ℝ, (fderiv ℝ u (x - t • y) y - fderiv ℝ u x y) ^ 2 ≤
      ‖y‖ ^ 2 * ‖fderiv ℝ u (x - t • y) - fderiv ℝ u x‖ ^ 2 := by
    intro t
    have h1 : |fderiv ℝ u (x - t • y) y - fderiv ℝ u x y| ≤
        ‖fderiv ℝ u (x - t • y) - fderiv ℝ u x‖ * ‖y‖ := by
      have := (fderiv ℝ u (x - t • y) - fderiv ℝ u x).le_opNorm y
      simpa [Real.norm_eq_abs] using this
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    calc _ ≤ _ := h2
      _ = _ := by ring
  have hmono := integral_mono (hint hgc2) ((hint hKc).const_mul (‖y‖ ^ 2)) hgK
  rw [integral_const_mul] at hmono
  rw [sub_sub_fderiv_eq_integral hu, intervalIntegral.integral_of_le zero_le_one,
    ← ofReal_integral_eq_lintegral_ofReal (hint hKc)
      (Eventually.of_forall fun t => sq_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hJ.trans hmono)

/-- One slice `y` of the Tonelli bound. -/
theorem lintegral_molKer_slice_le {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) (T : ℝ) {C : ℝ}
    (hG : ∀ z : R3, ‖z‖ ≤ molEps T →
      ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ u (x - z) - fderiv ℝ u x‖ ^ 2) ≤ ENNReal.ofReal C)
    (y : R3) : ∫⁻ x, ENNReal.ofReal (molKer T y) * (ENNReal.ofReal (‖y‖ ^ 2) *
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (‖fderiv ℝ u (x - t • y) - fderiv ℝ u x‖ ^ 2)) ≤
      ENNReal.ofReal (molKer T y) * ENNReal.ofReal (molEps T ^ 2 * C) := by
  have hD : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  by_cases hy0 : molKer T y = 0
  · simp [hy0]
  have hyε : ‖y‖ < molEps T := norm_lt_of_molKer_ne_zero T hy0
  refine mul_le_mul' le_rfl ?_
  have hsw : ∫⁻ x, ∫⁻ t in Ioc (0 : ℝ) 1,
      ENNReal.ofReal (‖fderiv ℝ u (x - t • y) - fderiv ℝ u x‖ ^ 2) =
      ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x,
        ENNReal.ofReal (‖fderiv ℝ u (x - t • y) - fderiv ℝ u x‖ ^ 2) := by
    refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
    change Measurable fun p : R3 × ℝ =>
      ENNReal.ofReal (‖fderiv ℝ u (p.1 - p.2 • y) - fderiv ℝ u p.1‖ ^ 2)
    exact (ENNReal.continuous_ofReal.comp (((hD.comp (continuous_fst.sub
      (continuous_snd.smul continuous_const))).sub (hD.comp continuous_fst)).norm.pow 2)).measurable
  have hle : ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x,
      ENNReal.ofReal (‖fderiv ℝ u (x - t • y) - fderiv ℝ u x‖ ^ 2) ≤
      ∫⁻ _t in Ioc (0 : ℝ) 1, ENNReal.ofReal C := by
    refine setLIntegral_mono measurable_const fun t ht => hG _ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    have := ht.2
    nlinarith [norm_nonneg y]
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one] at hle
  rw [hsw, ENNReal.ofReal_mul (sq_nonneg _)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hyε.le 2)) hle

/-- **The smooth estimate**: if `∫ ‖Du(· − z) − Du‖² ≤ C` for `|z| ≤ ε`, then
`∫ (u − ρ_ε ⋆ u)² ≤ ε² C`. -/
theorem lintegral_sq_sub_molH_le {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) (T : ℝ) {C : ℝ}
    (hG : ∀ z : R3, ‖z‖ ≤ molEps T →
      ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ u (x - z) - fderiv ℝ u x‖ ^ 2) ≤ ENNReal.ofReal C) :
    ∫⁻ x, ENNReal.ofReal ((u x - molH T u x) ^ 2) ≤ ENNReal.ofReal (molEps T ^ 2 * C) := by
  have hcu : Continuous u := hu.continuous
  have hD : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have hKm : Measurable fun q : (R3 × R3) × ℝ =>
      ENNReal.ofReal (‖fderiv ℝ u (q.1.1 - q.2 • q.1.2) - fderiv ℝ u q.1.1‖ ^ 2) := by
    refine (ENNReal.continuous_ofReal.comp ?_).measurable
    exact ((hD.comp (continuous_fst.fst.sub (continuous_snd.smul continuous_fst.snd))).sub
      (hD.comp continuous_fst.fst)).norm.pow 2
  have hΦm : Measurable fun p : R3 × R3 => ∫⁻ t in Ioc (0 : ℝ) 1,
      ENNReal.ofReal (‖fderiv ℝ u (p.1 - t • p.2) - fderiv ℝ u p.1‖ ^ 2) :=
    hKm.lintegral_prod_right'
  have hpt : ∀ x, ENNReal.ofReal ((u x - molH T u x) ^ 2) ≤
      ∫⁻ y, ENNReal.ofReal (molKer T y) * (ENNReal.ofReal (‖y‖ ^ 2) * ∫⁻ t in Ioc (0 : ℝ) 1,
        ENNReal.ofReal (‖fderiv ℝ u (x - t • y) - fderiv ℝ u x‖ ^ 2)) := by
    intro x
    have hFc : Continuous fun y => u x - u (x - y) - fderiv ℝ u x y :=
      (continuous_const.sub (hcu.comp (continuous_const.sub continuous_id))).sub
        (fderiv ℝ u x).continuous
    have hFc2 : Continuous fun y => (u x - u (x - y) - fderiv ℝ u x y) ^ 2 := hFc.pow 2
    have hJ := sq_integral_mul_le (μ := volume) (w := molKer T)
      (f := fun y => u x - u (x - y) - fderiv ℝ u x y) (molKer_nonneg T)
      (integral_molKer T) (integrable_molKer T) (integrable_molKer_mul T hFc)
      (integrable_molKer_mul T hFc2)
    rw [sub_molH_eq_integral hu T x]
    refine (ENNReal.ofReal_le_ofReal hJ).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_molKer_mul T hFc2)
      (Eventually.of_forall fun y => mul_nonneg (molKer_nonneg T y) (sq_nonneg _))]
    refine lintegral_mono fun y => ?_
    rw [ENNReal.ofReal_mul (molKer_nonneg T y)]
    exact mul_le_mul' le_rfl (ofReal_sq_sub_sub_fderiv_le hu x y)
  have hswap : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (molKer T y) * (ENNReal.ofReal (‖y‖ ^ 2) *
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (‖fderiv ℝ u (x - t • y) - fderiv ℝ u x‖ ^ 2)) =
      ∫⁻ y, ∫⁻ x, ENNReal.ofReal (molKer T y) * (ENNReal.ofReal (‖y‖ ^ 2) *
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (‖fderiv ℝ u (x - t • y) - fderiv ℝ u x‖ ^ 2)) := by
    refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
    exact (ENNReal.continuous_ofReal.comp
      ((continuous_molKer T).comp continuous_snd)).measurable.mul
      ((ENNReal.continuous_ofReal.comp (continuous_snd.norm.pow 2)).measurable.mul hΦm)
  have hy : ∀ y, ∫⁻ x, ENNReal.ofReal (molKer T y) * (ENNReal.ofReal (‖y‖ ^ 2) *
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (‖fderiv ℝ u (x - t • y) - fderiv ℝ u x‖ ^ 2)) ≤
      ENNReal.ofReal (molKer T y) * ENNReal.ofReal (molEps T ^ 2 * C) :=
    fun y => lintegral_molKer_slice_le hu T hG y
  calc ∫⁻ x, ENNReal.ofReal ((u x - molH T u x) ^ 2)
      ≤ _ := lintegral_mono hpt
    _ = _ := hswap
    _ ≤ ∫⁻ y, ENNReal.ofReal (molKer T y) * ENNReal.ofReal (molEps T ^ 2 * C) :=
        lintegral_mono hy
    _ = ENNReal.ofReal (molEps T ^ 2 * C) := by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_molKer T)
          (Eventually.of_forall (molKer_nonneg T)), integral_molKer, ENNReal.ofReal_one, one_mul]

/-! ## Section 4: continuity of translation in `L²` -/

/-- **`L²` continuity of translation**: `∫ (f(x − z) − f(x))² ≤ δ` for `|z|` small. -/
theorem exists_translate_sq_le {f : R3 → ℝ} (hf : MemLp f 2 volume) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ z : R3, ‖z‖ < r →
      ∫⁻ x, ENNReal.ofReal ((f (x - z) - f x) ^ 2) ≤ ENNReal.ofReal δ := by
  have hf' : MemLp f (ENNReal.ofReal 2) volume := by simpa using hf
  obtain ⟨g, hgcs, hfg, hgc, hgL⟩ := hf'.exists_hasCompactSupport_integral_rpow_sub_le
    (by norm_num : (0 : ℝ) < 2) (by positivity : 0 < δ / 9)
  have hgL2 : MemLp g 2 volume := by simpa using hgL
  have hd2 : MemLp (fun x => f x - g x) 2 volume := hf.sub hgL2
  have hdi : Integrable fun x => 3 * (f x - g x) ^ 2 := hd2.integrable_sq.const_mul 3
  have hfg' : ∫ x, 3 * (f x - g x) ^ 2 ≤ 3 * (δ / 9) := by
    rw [integral_const_mul]
    have : ∫ x, (f x - g x) ^ 2 = ∫ x, ‖f x - g x‖ ^ (2 : ℝ) := by
      congr 1; funext x; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    linarith
  have hdl : ∫⁻ x, ENNReal.ofReal (3 * (f x - g x) ^ 2) ≤ ENNReal.ofReal (3 * (δ / 9)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hdi
      (Eventually.of_forall fun x => by positivity)]
    exact ENNReal.ofReal_le_ofReal hfg'
  obtain ⟨R, hR⟩ := hgcs.isCompact.isBounded.subset_closedBall (0 : R3)
  have hg0 : ∀ x : R3, R < ‖x‖ → g x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hm => by
      have := hR hm
      rw [mem_closedBall_zero_iff] at this
      linarith
  have hVfin : volume (closedBall (0 : R3) (R + 1)) ≠ ⊤ := measure_closedBall_lt_top.ne
  set V : ℝ := (volume (closedBall (0 : R3) (R + 1))).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  set η : ℝ := Real.sqrt (δ / (9 * (V + 1))) with hη
  have hηpos : 0 < η := Real.sqrt_pos.2 (by positivity)
  have hη2 : η ^ 2 = δ / (9 * (V + 1)) := Real.sq_sqrt (by positivity)
  obtain ⟨r₀, hr₀, huc⟩ := Metric.uniformContinuous_iff.1
    (hgcs.uniformContinuous_of_continuous hgc) η hηpos
  refine ⟨min 1 r₀, lt_min one_pos hr₀, fun z hz => ?_⟩
  have hz1 : ‖z‖ < 1 := lt_of_lt_of_le hz (min_le_left _ _)
  have hzr : ‖z‖ < r₀ := lt_of_lt_of_le hz (min_le_right _ _)
  have hgpt : ∀ x, ENNReal.ofReal (3 * (g (x - z) - g x) ^ 2) ≤
      (closedBall (0 : R3) (R + 1)).indicator (fun _ => ENNReal.ofReal (3 * η ^ 2)) x := by
    intro x
    by_cases hx : x ∈ closedBall (0 : R3) (R + 1)
    · rw [indicator_of_mem hx]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have hd : dist (x - z) x < r₀ := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hzr
      have := huc hd
      rw [Real.dist_eq] at this
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this.le 2
    · rw [indicator_of_notMem hx]
      rw [mem_closedBall_zero_iff, not_le] at hx
      have h1 : R < ‖x‖ := by linarith
      have h2 : R < ‖x - z‖ := by
        have := norm_sub_norm_le x z
        linarith
      simp [hg0 x h1, hg0 _ h2]
  have hgl : ∫⁻ x, ENNReal.ofReal (3 * (g (x - z) - g x) ^ 2) ≤
      ENNReal.ofReal (3 * (δ / 9)) := by
    refine (lintegral_mono hgpt).trans ?_
    rw [lintegral_indicator_const measurableSet_closedBall, ← ENNReal.ofReal_toReal hVfin,
      ← hV, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hη2]
    have key : δ / (9 * (V + 1)) * V ≤ δ / 9 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc 3 * (δ / (9 * (V + 1))) * V = 3 * (δ / (9 * (V + 1)) * V) := by ring
      _ ≤ 3 * (δ / 9) := by linarith
  have hpt : ∀ x, ENNReal.ofReal ((f (x - z) - f x) ^ 2) ≤
      ENNReal.ofReal (3 * (f (x - z) - g (x - z)) ^ 2) +
        ENNReal.ofReal (3 * (g (x - z) - g x) ^ 2) +
        ENNReal.ofReal (3 * (f x - g x) ^ 2) := by
    intro x
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg (f (x - z) - g (x - z) - (g (x - z) - g x)),
      sq_nonneg (f (x - z) - g (x - z) + (f x - g x)),
      sq_nonneg (g (x - z) - g x + (f x - g x))]
  have hmA : AEMeasurable (fun x => ENNReal.ofReal (3 * (f (x - z) - g (x - z)) ^ 2)) volume :=
    (((hd2.aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_sub_right volume z)).aemeasurable.pow_const 2).const_mul 3).ennreal_ofReal
  have hmB : AEMeasurable (fun x => ENNReal.ofReal (3 * (g (x - z) - g x) ^ 2)) volume :=
    (ENNReal.continuous_ofReal.comp (continuous_const.mul
      (((hgc.comp (continuous_id.sub continuous_const)).sub hgc).pow 2))).measurable.aemeasurable
  have hA : ∫⁻ x, ENNReal.ofReal (3 * (f (x - z) - g (x - z)) ^ 2) ≤
      ENNReal.ofReal (3 * (δ / 9)) :=
    (lintegral_sub_right_eq_self (μ := volume)
      (fun x => ENNReal.ofReal (3 * (f x - g x) ^ 2)) z).trans_le hdl
  calc ∫⁻ x, ENNReal.ofReal ((f (x - z) - f x) ^ 2)
      ≤ ∫⁻ x, (ENNReal.ofReal (3 * (f (x - z) - g (x - z)) ^ 2) +
        ENNReal.ofReal (3 * (g (x - z) - g x) ^ 2) +
        ENNReal.ofReal (3 * (f x - g x) ^ 2)) := lintegral_mono hpt
    _ = (∫⁻ x, ENNReal.ofReal (3 * (f (x - z) - g (x - z)) ^ 2)) +
        (∫⁻ x, ENNReal.ofReal (3 * (g (x - z) - g x) ^ 2)) +
        ∫⁻ x, ENNReal.ofReal (3 * (f x - g x) ^ 2) := by
      have hmAB : AEMeasurable (fun x => ENNReal.ofReal (3 * (f (x - z) - g (x - z)) ^ 2) +
          ENNReal.ofReal (3 * (g (x - z) - g x) ^ 2)) volume := hmA.add hmB
      rw [lintegral_add_left' hmAB, lintegral_add_left' hmA]
    _ ≤ ENNReal.ofReal (3 * (δ / 9)) + ENNReal.ofReal (3 * (δ / 9)) +
        ENNReal.ofReal (3 * (δ / 9)) := add_le_add (add_le_add hA hgl) hdl
    _ = ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-! ## Section 5: assembly -/

/-- `‖L‖ ≤ ∑_m |L e_m|` for a functional on `ℝ³`. -/
theorem norm_clm_le_sum (L : R3 →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ m, |L (EuclideanSpace.single m (1 : ℝ))| := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun m _ => abs_nonneg _) fun v => ?_
  have hv : v = ∑ m, v m • EuclideanSpace.single m (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
    simp [EuclideanSpace.basisFun_apply]
  have hcomp : ∀ m, |v m| ≤ ‖v‖ := fun m => by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v m
  calc ‖L v‖ = |∑ m, v m * L (EuclideanSpace.single m (1 : ℝ))| := by
        rw [Real.norm_eq_abs]
        conv_lhs => rw [hv]
        simp [map_sum, map_smul]
    _ ≤ ∑ m, |v m * L (EuclideanSpace.single m (1 : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m, ‖v‖ * |L (EuclideanSpace.single m (1 : ℝ))| := Finset.sum_le_sum fun m _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hcomp m) (abs_nonneg _)
    _ = (∑ m, |L (EuclideanSpace.single m (1 : ℝ))|) * ‖v‖ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ => mul_comm _ _

theorem sq_sum_abs_le (c : Fin 3 → ℝ) : (∑ m, |c m|) ^ 2 ≤ 3 * ∑ m, c m ^ 2 := by
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (|c 0| - |c 1|), sq_nonneg (|c 1| - |c 2|), sq_nonneg (|c 0| - |c 2|),
    sq_abs (c 0), sq_abs (c 1), sq_abs (c 2)]

variable {h : R3 → ℝ} {a : R3 → R3}

/-- The translation defect of `DH_s` through `a`: if every component `a_m` has translation
defect `≤ δ` at `z`, then `∫ ‖DH_s(· − z) − DH_s‖² ≤ ∑_m 9 (2 ‖ρ_s ⋆ a_m − a_m‖₂² + δ)`. -/
theorem lintegral_fderiv_molH_translate_le (hh : MemLp h 2 volume) (hw : HasWeakGrad h a)
    (ha : MemLp a 2 volume) (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (z : R3)
    (hz : ∀ m : Fin 3, ∫⁻ x, ENNReal.ofReal
      ((inner ℝ (a (x - z)) (EuclideanSpace.single m (1 : ℝ)) -
        inner ℝ (a x) (EuclideanSpace.single m (1 : ℝ))) ^ 2) ≤ ENNReal.ofReal δ) :
    ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ (molH s h) (x - z) - fderiv ℝ (molH s h) x‖ ^ 2) ≤
      ENNReal.ofReal (∑ m : Fin 3, 9 * (2 * (∫ x, (molH s (fun y =>
        inner ℝ (a y) (EuclideanSpace.single m (1 : ℝ))) x -
          inner ℝ (a x) (EuclideanSpace.single m (1 : ℝ))) ^ 2) + δ)) := by
  have hl : LocallyIntegrable h := hh.locallyIntegrable (by norm_num)
  set e : Fin 3 → R3 := fun m => EuclideanSpace.single m (1 : ℝ) with he
  set am : Fin 3 → R3 → ℝ := fun m x => inner ℝ (a x) (e m) with ham
  have ham2 : ∀ m, MemLp (am m) 2 volume := fun m => ha.inner_const _
  have hAm : ∀ m, MemLp (fun x => molH s (am m) x - am m x) 2 volume := fun m =>
    (memLp_molH_and_integral_sq_le s (ham2 m)).1.sub (ham2 m)
  have hDu : ∀ p m, fderiv ℝ (molH s h) p (e m) = molH s (am m) p :=
    fun p m => fderiv_molH_apply s hl hw p (e m)
  have hpt : ∀ x, ENNReal.ofReal (‖fderiv ℝ (molH s h) (x - z) - fderiv ℝ (molH s h) x‖ ^ 2) ≤
      ∑ m, (ENNReal.ofReal (9 * (molH s (am m) (x - z) - am m (x - z)) ^ 2) +
        ENNReal.ofReal (9 * (am m (x - z) - am m x) ^ 2) +
        ENNReal.ofReal (9 * (molH s (am m) x - am m x) ^ 2)) := by
    intro x
    have h1 : ‖fderiv ℝ (molH s h) (x - z) - fderiv ℝ (molH s h) x‖ ≤
        ∑ m, |molH s (am m) (x - z) - molH s (am m) x| := by
      refine (norm_clm_le_sum _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [FunLike.coe_sub, Pi.sub_apply]
      exact congrArg abs (by rw [hDu, hDu])
    have h2 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (sq_sum_abs_le fun m => molH s (am m) (x - z) - molH s (am m) x)
    have h3 : ∀ m, 3 * (molH s (am m) (x - z) - molH s (am m) x) ^ 2 ≤
        9 * (molH s (am m) (x - z) - am m (x - z)) ^ 2 + 9 * (am m (x - z) - am m x) ^ 2 +
          9 * (molH s (am m) x - am m x) ^ 2 := by
      intro m
      nlinarith [sq_nonneg (molH s (am m) (x - z) - am m (x - z) - (am m (x - z) - am m x)),
        sq_nonneg (molH s (am m) (x - z) - am m (x - z) + (molH s (am m) x - am m x)),
        sq_nonneg (am m (x - z) - am m x + (molH s (am m) x - am m x))]
    have h4 : ‖fderiv ℝ (molH s h) (x - z) - fderiv ℝ (molH s h) x‖ ^ 2 ≤
        ∑ m, (9 * (molH s (am m) (x - z) - am m (x - z)) ^ 2 +
          9 * (am m (x - z) - am m x) ^ 2 + 9 * (molH s (am m) x - am m x) ^ 2) :=
      h2.trans (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun m _ => h3 m)
    refine (ENNReal.ofReal_le_ofReal h4).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun m _ => by positivity)]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hm1 : ∀ m, AEMeasurable
      (fun x => ENNReal.ofReal (9 * (molH s (am m) (x - z) - am m (x - z)) ^ 2)) volume :=
    fun m => ((((hAm m).aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_sub_right volume z)).aemeasurable.pow_const 2).const_mul 9).ennreal_ofReal
  have hm2 : ∀ m, AEMeasurable
      (fun x => ENNReal.ofReal (9 * (am m (x - z) - am m x) ^ 2)) volume :=
    fun m => (((((ham2 m).aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_sub_right volume z)).sub
        (ham2 m).aestronglyMeasurable).aemeasurable.pow_const 2).const_mul 9).ennreal_ofReal
  have hI3 : ∀ m, ∫⁻ x, ENNReal.ofReal (9 * (molH s (am m) x - am m x) ^ 2) =
      ENNReal.ofReal (9 * ∫ x, (molH s (am m) x - am m x) ^ 2) := fun m => by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
      ((hAm m).integrable_sq.const_mul 9) (Eventually.of_forall fun x => by positivity)]
  have hI1 : ∀ m, ∫⁻ x, ENNReal.ofReal (9 * (molH s (am m) (x - z) - am m (x - z)) ^ 2) =
      ENNReal.ofReal (9 * ∫ x, (molH s (am m) x - am m x) ^ 2) := fun m =>
    (lintegral_sub_right_eq_self (μ := volume)
      (fun x => ENNReal.ofReal (9 * (molH s (am m) x - am m x) ^ 2)) z).trans (hI3 m)
  have hI2 : ∀ m, ∫⁻ x, ENNReal.ofReal (9 * (am m (x - z) - am m x) ^ 2) ≤
      ENNReal.ofReal (9 * δ) := fun m => by
    simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl (hz m)
  have hm3 : ∀ m, AEMeasurable
      (fun x => ENNReal.ofReal (9 * (molH s (am m) x - am m x) ^ 2)) volume :=
    fun m => (((hAm m).aestronglyMeasurable.aemeasurable.pow_const 2).const_mul 9).ennreal_ofReal
  have hm12 : ∀ m, AEMeasurable
      (fun x => ENNReal.ofReal (9 * (molH s (am m) (x - z) - am m (x - z)) ^ 2) +
        ENNReal.ofReal (9 * (am m (x - z) - am m x) ^ 2)) volume :=
    fun m => (hm1 m).add (hm2 m)
  have hE0 : ∀ m, 0 ≤ ∫ x, (molH s (am m) x - am m x) ^ 2 :=
    fun m => integral_nonneg fun x => sq_nonneg _
  have hm123 : ∀ m ∈ Finset.univ, AEMeasurable
      (fun x => ENNReal.ofReal (9 * (molH s (am m) (x - z) - am m (x - z)) ^ 2) +
        ENNReal.ofReal (9 * (am m (x - z) - am m x) ^ 2) +
        ENNReal.ofReal (9 * (molH s (am m) x - am m x) ^ 2)) volume :=
    fun m _ => (hm12 m).add (hm3 m)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_finsetSum' _ hm123,
    ENNReal.ofReal_sum_of_nonneg (fun m _ => by have := hE0 m; positivity)]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [lintegral_add_left' (hm12 m), lintegral_add_left' (hm1 m), hI1, hI3]
  calc _ ≤ ENNReal.ofReal (9 * ∫ x, (molH s (am m) x - am m x) ^ 2) + ENNReal.ofReal (9 * δ) +
        ENNReal.ofReal (9 * ∫ x, (molH s (am m) x - am m x) ^ 2) :=
        add_le_add (add_le_add le_rfl (hI2 m)) le_rfl
    _ = _ := by
      have := hE0 m
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- **Fixed `T`, fixed `s`**: with `H_s = ρ_s ⋆ h`,
`∫ (h − ρ_ε ⋆ h)² ≤ 6 ‖H_s − h‖₂² + 3 ε² ∑_m 9 (2 ‖ρ_s ⋆ a_m − a_m‖₂² + δ)` as soon as every
`a_m` has translation defect `≤ δ` on `|z| ≤ ε`. -/
theorem integral_sq_sub_molH_le_of (hh : MemLp h 2 volume) (hw : HasWeakGrad h a)
    (ha : MemLp a 2 volume) (T s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hz : ∀ z : R3, ‖z‖ ≤ molEps T → ∀ m : Fin 3, ∫⁻ x, ENNReal.ofReal
      ((inner ℝ (a (x - z)) (EuclideanSpace.single m (1 : ℝ)) -
        inner ℝ (a x) (EuclideanSpace.single m (1 : ℝ))) ^ 2) ≤ ENNReal.ofReal δ) :
    ∫ x, (h x - molH T h x) ^ 2 ≤ 3 * (∫ x, (molH s h x - h x) ^ 2) +
      3 * (molEps T ^ 2 * ∑ m : Fin 3, 9 * (2 * (∫ x, (molH s (fun y =>
        inner ℝ (a y) (EuclideanSpace.single m (1 : ℝ))) x -
          inner ℝ (a x) (EuclideanSpace.single m (1 : ℝ))) ^ 2) + δ)) +
      3 * (∫ x, (molH s h x - h x) ^ 2) := by
  have hl : LocallyIntegrable h := hh.locallyIntegrable (by norm_num)
  set C : ℝ := ∑ m : Fin 3, 9 * (2 * (∫ x, (molH s (fun y =>
        inner ℝ (a y) (EuclideanSpace.single m (1 : ℝ))) x -
          inner ℝ (a x) (EuclideanSpace.single m (1 : ℝ))) ^ 2) + δ) with hCdef
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun m _ => by
    have : 0 ≤ ∫ x, (molH s (fun y =>
        inner ℝ (a y) (EuclideanSpace.single m (1 : ℝ))) x -
          inner ℝ (a x) (EuclideanSpace.single m (1 : ℝ))) ^ 2 :=
      integral_nonneg fun x => sq_nonneg _
    positivity
  set u := molH s h with hu
  have hu1 : ContDiff ℝ 1 u := contDiff_molH s hl
  have hu2 : MemLp u 2 volume := (memLp_molH_and_integral_sq_le s hh).1
  have hC := lintegral_sq_sub_molH_le hu1 T (C := C) fun z hzε =>
    lintegral_fderiv_molH_translate_le hh hw ha s hδ z (hz z hzε)
  have hTu : MemLp (molH T u) 2 volume := (memLp_molH_and_integral_sq_le T hu2).1
  have hTh : MemLp (molH T h) 2 volume := (memLp_molH_and_integral_sq_le T hh).1
  have hdiff : MemLp (fun w => u w - h w) 2 volume := hu2.sub hh
  have hTd := memLp_molH_and_integral_sq_le T hdiff
  have hsm : MemLp (fun x => u x - molH T u x) 2 volume := hu2.sub hTu
  have hCb : ∫ x, (u x - molH T u x) ^ 2 ≤ molEps T ^ 2 * C := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _)
      hsm.integrable_sq.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hC
  have h3 : ∫ x, (molH T (fun w => u w - h w) x) ^ 2 ≤ ∫ x, (u x - h x) ^ 2 := by
    have := hTd.2
    simpa [Real.norm_eq_abs, sq_abs] using this
  have hpt : ∀ x, (h x - molH T h x) ^ 2 ≤ 3 * (u x - h x) ^ 2 +
      3 * (u x - molH T u x) ^ 2 + 3 * (molH T (fun w => u w - h w) x) ^ 2 := by
    intro x
    rw [molH_sub T hu2 hh x]
    nlinarith [sq_nonneg ((u x - h x) + (u x - molH T u x)),
      sq_nonneg ((u x - h x) + (molH T u x - molH T h x)),
      sq_nonneg ((u x - molH T u x) - (molH T u x - molH T h x))]
  have i1 : Integrable fun x => 3 * (u x - h x) ^ 2 := hdiff.integrable_sq.const_mul 3
  have i2 : Integrable fun x => 3 * (u x - molH T u x) ^ 2 := hsm.integrable_sq.const_mul 3
  have i3 : Integrable fun x => 3 * (molH T (fun w => u w - h w) x) ^ 2 :=
    hTd.1.integrable_sq.const_mul 3
  have i12 : Integrable fun x => 3 * (u x - h x) ^ 2 + 3 * (u x - molH T u x) ^ 2 := i1.add i2
  have i0 : Integrable fun x => (h x - molH T h x) ^ 2 := (hh.sub hTh).integrable_sq
  have hmain : ∫ x, (h x - molH T h x) ^ 2 ≤ ∫ x, (3 * (u x - h x) ^ 2 +
      3 * (u x - molH T u x) ^ 2 + 3 * (molH T (fun w => u w - h w) x) ^ 2) :=
    integral_mono i0 (i12.add i3) hpt
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul] at hmain
  linarith

/-- **The smoothing rate (paper line 999)**: for `h ∈ L²(ℝ³)` with weak gradient `a ∈ L²`,
`T² ‖h − ρ_ε ⋆ h‖₂² → 0`, i.e. `‖h − ρ_ε ⋆ h‖₂ = o(ε)` with `ε = 1/T`. -/
theorem tendsto_sq_mul_integral_sq_sub_molH {h : R3 → ℝ} {a : R3 → R3} {B R : ℝ}
    (hh : MemLp h 2 volume) (_hB : ∀ x, |h x| ≤ B) (_hR : ∀ y, R < ‖y‖ → h y = 0)
    (hw : HasWeakGrad h a) (ha : MemLp a 2 volume) :
    Tendsto (fun T => T ^ 2 * ∫ x, (h x - molH T h x) ^ 2) atTop (𝓝 0) := by
  have ham2 : ∀ m : Fin 3, MemLp (fun x => inner ℝ (a x) (EuclideanSpace.single m (1 : ℝ)))
      2 volume := fun m => ha.inner_const _
  rw [Metric.tendsto_nhds]
  intro c hc
  have hδ0 : 0 < c / 100 := by positivity
  have hr := fun m => exists_translate_sq_le (ham2 m) hδ0
  choose r hr0 hrz using hr
  set r' := min (r 0) (min (r 1) (r 2)) with hr'
  have hr'0 : 0 < r' := lt_min (hr0 0) (lt_min (hr0 1) (hr0 2))
  have hr'le : ∀ m, r' ≤ r m := by
    intro m
    fin_cases m
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    tendsto_molEps.eventually (gt_mem_nhds hr'0)] with T hT1 hTr
  have hz : ∀ z : R3, ‖z‖ ≤ molEps T → ∀ m : Fin 3, ∫⁻ x, ENNReal.ofReal
      ((inner ℝ (a (x - z)) (EuclideanSpace.single m (1 : ℝ)) -
        inner ℝ (a x) (EuclideanSpace.single m (1 : ℝ))) ^ 2) ≤ ENNReal.ofReal (c / 100) :=
    fun z hz m => hrz m z (lt_of_le_of_lt hz (lt_of_lt_of_le hTr (hr'le m)))
  -- let `s → ∞` in the fixed-`T` bound
  have hd : Tendsto (fun s => ∫ x, (molH s h x - h x) ^ 2) atTop (𝓝 0) := by
    simpa [Real.norm_eq_abs, sq_abs] using tendsto_integral_sq_molH_sub hh
  have hes : ∀ m : Fin 3, Tendsto (fun s => ∫ x, (molH s (fun y =>
      inner ℝ (a y) (EuclideanSpace.single m (1 : ℝ))) x -
        inner ℝ (a x) (EuclideanSpace.single m (1 : ℝ))) ^ 2) atTop (𝓝 0) := fun m => by
    simpa [Real.norm_eq_abs, sq_abs] using tendsto_integral_sq_molH_sub (ham2 m)
  have hlim := ((hd.const_mul 3).add (((tendsto_finsetSum Finset.univ fun m _ =>
    (((hes m).const_mul 2).add_const (c / 100)).const_mul 9).const_mul (molEps T ^ 2)).const_mul
      3)).add (hd.const_mul 3)
  have key := ge_of_tendsto' hlim fun s =>
    integral_sq_sub_molH_le_of hh hw ha T s hδ0.le hz
  simp only [mul_zero, zero_add, add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at key
  have hI0 : 0 ≤ ∫ x, (h x - molH T h x) ^ 2 := integral_nonneg fun x => sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (sq_nonneg _) hI0)]
  have hε : molEps T = T⁻¹ := molEps_eq T hT1
  have hT0 : 0 < T := by linarith
  calc T ^ 2 * ∫ x, (h x - molH T h x) ^ 2
      ≤ T ^ 2 * (3 * (molEps T ^ 2 * ((3 : ℝ) * (9 * (c / 100))))) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast key) (sq_nonneg _)
    _ = 81 * (c / 100) := by rw [hε]; field_simp; ring
    _ < c := by linarith

end MathlibExt.Analysis.Scattering.W12MollifiedRate3D
