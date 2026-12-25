/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12MollifiedGrad3D

/-!
# The mollified limits (3.5) (RC1 rung R3c, part 3b-3)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, (3.5): for `h` bounded, vanishing off `B_R`, with weak
gradient `a ∈ L²`, and `γ = e^{2h}`, `χ_T = e^{-H_T}`, `H_T = ρ_T ⋆ h`, the coefficients of
Definition 2.2 converge in `L¹` as `T → ∞`:

* `tendsto_coefR`: `‖r_T‖₁ → 0`;
* `tendsto_coefG`: `G_{T,m} → ∂_m h = ⟪a, e_m⟫` in `L¹`;
* `tendsto_coefV`: `V_T → |∇h|² = ∑ₘ ⟪a, e_m⟫²` in `L¹`.

These are the inputs `hr`, `hG`, `hV` of `W12RotationLimit3D.rotKernel_uniform_limit`.
Two `L¹`-from-`L²` helpers: `tendsto_integral_abs_of_sq` (support in a set of finite measure) and
`tendsto_integral_abs_sq_sub_sq`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12MollifiedLimits3D

open MeasureTheory Filter Set Metric Topology
open scoped ENNReal

open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D (unitE)
open MathlibExt.Analysis.Scattering.W12PairingExpand3D
open MathlibExt.Analysis.Scattering.W12MollifiedFamily3D
open MathlibExt.Analysis.Scattering.W12MollifiedL2Limit3D
open MathlibExt.Analysis.Scattering.W12MollifiedGrad3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: `L¹` from `L²` -/

theorem two_mul_abs_le (η u : ℝ) : 2 * η * |u| ≤ u ^ 2 + η ^ 2 := by
  nlinarith [sq_nonneg (|u| - η), sq_abs u]

/-- A square-integrable function vanishing a.e. off a set of finite measure is integrable. -/
theorem integrable_of_sq {S : Set R3} (hS : MeasurableSet S) (hSf : volume S ≠ ⊤) {y : R3 → ℝ}
    (hym : AEStronglyMeasurable y) (hy2 : Integrable fun x => y x ^ 2)
    (hy0 : ∀ᵐ x, x ∉ S → y x = 0) : Integrable y := by
  have hind : Integrable (S.indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff hS).mpr (integrableOn_const (C := (1 : ℝ)) (hs := hSf))
  refine ((hy2.add hind).div_const 2).mono' hym ?_
  filter_upwards [hy0] with x hx
  rw [Real.norm_eq_abs, Pi.add_apply]
  have h2 := two_mul_abs_le 1 (y x)
  by_cases hxS : x ∈ S
  · rw [indicator_of_mem hxS]
    linarith
  · rw [indicator_of_notMem hxS, hx hxS, abs_zero]
    positivity

/-- **`L¹` from `L²` on a set of finite measure**: if `∫ u_T² → 0` and every `u_T` vanishes a.e.
off `S`, `volume S < ∞`, then `∫ |u_T| → 0`. -/
theorem tendsto_integral_abs_of_sq {S : Set R3} (hS : MeasurableSet S) (hSf : volume S ≠ ⊤)
    {u : ℝ → R3 → ℝ}
    (hu2 : ∀ T, Integrable fun x => u T x ^ 2) (hu0 : ∀ T, ∀ᵐ x, x ∉ S → u T x = 0)
    (hlim : Tendsto (fun T => ∫ x, u T x ^ 2) atTop (𝓝 0)) :
    Tendsto (fun T => ∫ x, |u T x|) atTop (𝓝 0) := by
  set V := volume.real S with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η := ε / (V + 1) with hη
  have hη0 : 0 < η := by positivity
  have hev := (Metric.tendsto_nhds.mp hlim) (η * ε) (by positivity)
  filter_upwards [hev] with T hT
  have hnn2 : 0 ≤ ∫ x, u T x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn2] at hT
  have hind : Integrable (S.indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff hS).mpr (integrableOn_const (C := (1 : ℝ)) (hs := hSf))
  set bd : R3 → ℝ := fun x => u T x ^ 2 / (2 * η) + η / 2 * S.indicator (fun _ => (1 : ℝ)) x
  have hbd : Integrable bd := ((hu2 T).div_const _).add (hind.const_mul _)
  have hle : ∀ᵐ x, |u T x| ≤ bd x := by
    filter_upwards [hu0 T] with x hx
    have h2 := two_mul_abs_le η (u T x)
    by_cases hxS : x ∈ S
    · simp only [bd, indicator_of_mem hxS, mul_one]
      rw [div_add_div _ _ (by positivity) two_ne_zero, le_div_iff₀ (by positivity)]
      nlinarith
    · simp only [bd, indicator_of_notMem hxS, hx hxS, abs_zero, mul_zero, add_zero]
      positivity
  have hint : ∫ x, bd x = (∫ x, u T x ^ 2) / (2 * η) + η / 2 * V := by
    simp only [bd]
    rw [integral_add ((hu2 T).div_const _) (hind.const_mul _), integral_div, integral_const_mul,
      integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one, hV]
  have habs0 : 0 ≤ ∫ x, |u T x| := integral_nonneg fun _ => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg habs0]
  calc ∫ x, |u T x| ≤ ∫ x, bd x :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hbd hle
    _ = (∫ x, u T x ^ 2) / (2 * η) + η / 2 * V := hint
    _ < ε := by
        have h1 : (∫ x, u T x ^ 2) / (2 * η) < ε / 2 := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith
        have h2 : η / 2 * V < ε / 2 := by
          rw [hη]
          have : ε / (V + 1) * V < ε := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith
          linarith
        linarith

/-- **`L¹` convergence of squares**: if `∫ u_T² → 0` and `y ∈ L²`, then
`∫ |(u_T + y)² - y²| → 0`. -/
theorem tendsto_integral_abs_sq_sub_sq {u : ℝ → R3 → ℝ} {y : R3 → ℝ}
    (hu2 : ∀ T, Integrable fun x => u T x ^ 2) (hy2 : Integrable fun x => y x ^ 2)
    (hlim : Tendsto (fun T => ∫ x, u T x ^ 2) atTop (𝓝 0)) :
    Tendsto (fun T => ∫ x, |(u T x + y x) ^ 2 - y x ^ 2|) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set Y := ∫ x, y x ^ 2 with hY
  have hY0 : 0 ≤ Y := integral_nonneg fun _ => sq_nonneg _
  set η := ε / (2 * (Y + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hev := (Metric.tendsto_nhds.mp hlim) (ε / (2 * (1 + 1 / η))) (by positivity)
  filter_upwards [hev] with T hT
  have hnn2 : 0 ≤ ∫ x, u T x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn2] at hT
  set bd : R3 → ℝ := fun x => (1 + 1 / η) * u T x ^ 2 + η * y x ^ 2
  have hbd : Integrable bd := ((hu2 T).const_mul _).add (hy2.const_mul _)
  have hle : ∀ x, |(u T x + y x) ^ 2 - y x ^ 2| ≤ bd x := by
    intro x
    have e : (u T x + y x) ^ 2 - y x ^ 2 = u T x ^ 2 + 2 * (u T x * y x) := by ring
    have h2 : 2 * |u T x * y x| ≤ u T x ^ 2 / η + η * y x ^ 2 := by
      rw [abs_mul]
      have := two_mul_abs_le (η * |y x|) (u T x)
      have hy' : (η * |y x|) ^ 2 = η ^ 2 * y x ^ 2 := by rw [mul_pow, sq_abs]
      rw [hy'] at this
      rw [div_add' _ _ _ hη0.ne', le_div_iff₀ hη0]
      nlinarith [abs_nonneg (u T x), abs_nonneg (y x)]
    rw [e]
    calc |u T x ^ 2 + 2 * (u T x * y x)| ≤ u T x ^ 2 + 2 * |u T x * y x| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_two]
      _ ≤ bd x := by
          simp only [bd]
          have : u T x ^ 2 / η = 1 / η * u T x ^ 2 := by ring
          nlinarith
  have hint : ∫ x, bd x = (1 + 1 / η) * (∫ x, u T x ^ 2) + η * Y := by
    simp only [bd]
    rw [integral_add ((hu2 T).const_mul _) (hy2.const_mul _), integral_const_mul,
      integral_const_mul]
  have habs0 : 0 ≤ ∫ x, |(u T x + y x) ^ 2 - y x ^ 2| := integral_nonneg fun _ => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg habs0]
  calc ∫ x, |(u T x + y x) ^ 2 - y x ^ 2| ≤ ∫ x, bd x :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hbd
          (Eventually.of_forall hle)
    _ = (1 + 1 / η) * (∫ x, u T x ^ 2) + η * Y := hint
    _ < ε := by
        have hc : 0 < 1 + 1 / η := by positivity
        have h1 : (1 + 1 / η) * (∫ x, u T x ^ 2) < ε / 2 :=
          calc (1 + 1 / η) * (∫ x, u T x ^ 2) < (1 + 1 / η) * (ε / (2 * (1 + 1 / η))) :=
                mul_lt_mul_of_pos_left hT hc
            _ = ε / 2 := by field_simp
        have h2 : η * Y < ε / 2 := by
          rw [hη, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
        linarith

/-! ## Section 2: the setting and pointwise facts -/

section Limits

variable {h : R3 → ℝ} {a : R3 → R3} {B R : ℝ}

theorem molEps_le_one (T : ℝ) : molEps T ≤ 1 := by
  unfold molEps
  exact inv_le_one_of_one_le₀ (le_max_right T 1)

theorem sub_molH_eq_zero_of_far (hR : ∀ y, R < ‖y‖ → h y = 0) (T : ℝ) {x : R3}
    (hx : R + 1 < ‖x‖) : h x - molH T h x = 0 := by
  have hx' : R + molEps T < ‖x‖ := lt_of_le_of_lt (by linarith [molEps_le_one T]) hx
  rw [hR x (by linarith), molH_eq_zero_of_far T hR hx', sub_zero]

theorem fderiv_molH_eq_zero_of_far (hR : ∀ y, R < ‖y‖ → h y = 0) (T : ℝ) {x : R3}
    (hx : R + 1 < ‖x‖) : fderiv ℝ (molH T h) x = 0 := by
  have hx' : R + molEps T < ‖x‖ := lt_of_le_of_lt (by linarith [molEps_le_one T]) hx
  rw [(molH_eventually_zero_of_far T hR hx').fderiv_eq]
  exact fderiv_const_apply 0

theorem exp_two_sub_le (hB : ∀ x, |h x| ≤ B) (T : ℝ) (x : R3) :
    Real.exp (2 * (h x - molH T h x)) ≤ Real.exp (4 * B) := by
  refine Real.exp_le_exp.mpr ?_
  have h1 := hB x
  have h2 := abs_molH_le T hB x
  have := abs_sub (h x) (molH T h x)
  have h3 := le_abs_self (h x - molH T h x)
  linarith

theorem measurableSet_ball' : MeasurableSet (closedBall (0 : R3) (R + 1)) :=
  isClosed_closedBall.measurableSet

theorem volume_ball_ne_top : volume (closedBall (0 : R3) (R + 1)) ≠ ⊤ :=
  measure_closedBall_lt_top.ne

theorem not_mem_ball {x : R3} (hx : x ∉ closedBall (0 : R3) (R + 1)) : R + 1 < ‖x‖ := by
  rw [mem_closedBall, dist_zero_right, not_le] at hx
  exact hx

theorem integrable_ind_const (c : ℝ) :
    Integrable ((closedBall (0 : R3) (R + 1)).indicator fun _ => c) :=
  (integrable_indicator_iff measurableSet_ball').mpr
    (integrableOn_const (C := c) (hs := volume_ball_ne_top))

theorem continuous_molH' (T : ℝ) (hh : MemLp h 2 volume) : Continuous (molH T h) :=
  (contDiff_molH T (hh.locallyIntegrable (by norm_num)) (n := 0)).continuous

theorem aesm_exp_sub (hh : MemLp h 2 volume) (T : ℝ) :
    AEStronglyMeasurable fun x => Real.exp (2 * (h x - molH T h x)) - 1 :=
  (Real.continuous_exp.comp_aestronglyMeasurable
    (aestronglyMeasurable_const.mul (hh.aestronglyMeasurable.sub
      (continuous_molH' T hh).aestronglyMeasurable))).sub aestronglyMeasurable_const

theorem ae_tendsto_exp_sub (hh : MemLp h 2 volume) :
    ∀ᵐ x, Tendsto (fun T => Real.exp (2 * (h x - molH T h x)) - 1) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_molH (hh.locallyIntegrable (by norm_num))] with x hx
  have hc : Continuous fun t : ℝ => Real.exp (2 * (h x - t)) - 1 := by fun_prop
  have := (hc.tendsto (h x)).comp hx
  simp only [sub_self, mul_zero, Real.exp_zero] at this
  exact this

/-- **DCT for the factor `e^{2(h - H_T)} - 1`** against an integrable weight `g`. -/
theorem tendsto_integral_exp_sub_mul (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    {g : R3 → ℝ} (hg : Integrable g) :
    Tendsto (fun T => ∫ x, |Real.exp (2 * (h x - molH T h x)) - 1| * |g x|) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ x : R3, (0 : ℝ) := by simp
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => (Real.exp (4 * B) + 1) * |g x|)
    (Eventually.of_forall fun T => ((aesm_exp_sub hh T).norm.mul hg.1.norm)) ?_
    (hg.norm.const_mul _) ?_
  · refine Eventually.of_forall fun T => Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (Real.exp_pos _), abs_one]
    linarith [exp_two_sub_le hB T x]
  · filter_upwards [ae_tendsto_exp_sub hh] with x hx
    have := (hx.abs).mul_const |g x|
    simpa using this

/-! ## Section 3: the three limits -/

/-- **(3.5), `r`**: `‖r_T‖₁ → 0`. -/
theorem tendsto_coefR (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) :
    Tendsto (fun T => ∫ x, ‖coefR (fun y => Real.exp (2 * h y)) (molChi T h) x‖) atTop
      (𝓝 0) := by
  simp only [coefR_exp, Complex.norm_real, Real.norm_eq_abs]
  have hg := integrable_ind_const (R := R) 1
  have := tendsto_integral_exp_sub_mul hh hB hg
  refine this.congr fun T => integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ closedBall (0 : R3) (R + 1)
  · simp [indicator_of_mem hx]
  · simp [indicator_of_notMem hx, sub_molH_eq_zero_of_far hR T (not_mem_ball hx)]

/-- **(3.5), `G`**: `G_{T,m} → ⟪a, e_m⟫` in `L¹`. -/
theorem tendsto_coefG (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume) (m : Fin 3) :
    Tendsto (fun T => ∫ x, ‖coefG (fun y => Real.exp (2 * h y)) (molChi T h) m x -
      ((inner ℝ (a x) (unitE m) : ℝ) : ℂ)‖) atTop (𝓝 0) := by
  have hl : LocallyIntegrable h := hh.locallyIntegrable (by norm_num)
  set S := closedBall (0 : R3) (R + 1)
  set am : R3 → ℝ := fun x => inner ℝ (a x) (unitE m)
  have ham2 : MemLp am 2 volume := ha.inner_const _
  have ham0 := ae_inner_eq_zero_of_far hR hl hw ha (unitE m)
  have hamS : ∀ᵐ x, x ∉ S → am x = 0 := by
    filter_upwards [ham0] with x hx hxS using hx (not_mem_ball hxS)
  have hami : Integrable am := integrable_of_sq measurableSet_ball' volume_ball_ne_top ham2.aestronglyMeasurable
    (by simpa [sq_abs] using ham2.norm.integrable_sq) hamS
  -- the gradient error `u_T = ∂_m H_T - a_m`
  set u : ℝ → R3 → ℝ := fun T x => fderiv ℝ (molH T h) x (unitE m) - am x
  have hu2 : ∀ T, Integrable fun x => u T x ^ 2 := by
    intro T
    have hmem := ((memLp_molH_and_integral_sq_le T ham2).1).sub ham2
    have := hmem.norm.integrable_sq
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp [u, fderiv_molH_apply T hl hw, am, sq_abs]
  have hu0 : ∀ T, ∀ᵐ x, x ∉ S → u T x = 0 := by
    intro T
    filter_upwards [hamS] with x hx hxS
    simp [u, fderiv_molH_eq_zero_of_far hR T (not_mem_ball hxS), hx hxS]
  have hulim : Tendsto (fun T => ∫ x, u T x ^ 2) atTop (𝓝 0) := by
    have := tendsto_integral_sq_fderiv_molH_sub hl hw ha (unitE m)
    simpa [u, am, sq_abs] using this
  have h1 := tendsto_integral_abs_of_sq measurableSet_ball' volume_ball_ne_top hu2 hu0 hulim
  have h2 := tendsto_integral_exp_sub_mul hh hB hami
  -- the pointwise bound and integrability of the dominating sum
  have hu1 : ∀ T, Integrable fun x => |u T x| := fun T =>
    (integrable_of_sq measurableSet_ball' volume_ball_ne_top
      (((contDiff_molH T hl (n := 1)).continuous_fderiv one_ne_zero).clm_apply
        continuous_const |>.aestronglyMeasurable.sub ham2.aestronglyMeasurable) (hu2 T) (hu0 T)).abs
  have he1 : ∀ T, Integrable fun x => |Real.exp (2 * (h x - molH T h x)) - 1| * |am x| :=
    fun T => (hami.abs.const_mul (Real.exp (4 * B) + 1)).mono'
      ((aesm_exp_sub hh T).norm.mul hami.1.norm) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        refine (abs_sub _ _).trans ?_
        rw [abs_of_pos (Real.exp_pos _), abs_one]
        linarith [exp_two_sub_le hB T x])
  have hP : Tendsto (fun T => Real.exp (4 * B) * (∫ x, |u T x|) +
      ∫ x, |Real.exp (2 * (h x - molH T h x)) - 1| * |am x|) atTop (𝓝 0) := by
    simpa using (h1.const_mul (Real.exp (4 * B))).add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hP
    (fun T => integral_nonneg fun _ => norm_nonneg _) fun T => ?_
  rw [← integral_const_mul, ← integral_add ((hu1 T).const_mul _) (he1 T)]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (((hu1 T).const_mul _).add (he1 T)) (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [coefG_exp T hl, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have e : Real.exp (2 * (h x - molH T h x)) * fderiv ℝ (molH T h) x (unitE m) - am x =
      Real.exp (2 * (h x - molH T h x)) * u T x +
        (Real.exp (2 * (h x - molH T h x)) - 1) * am x := by
    simp only [u]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact add_le_add (mul_le_mul_of_nonneg_right (exp_two_sub_le hB T x) (abs_nonneg _)) le_rfl

/-- **(3.5), `V`**: `V_T → ∑ₘ ⟪a, e_m⟫² = |∇h|²` in `L¹`. -/
theorem tendsto_coefV (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume) :
    Tendsto (fun T => ∫ x, ‖coefV (fun y => Real.exp (2 * h y)) (molChi T h) x -
      ((∑ m, (inner ℝ (a x) (unitE m)) ^ 2 : ℝ) : ℂ)‖) atTop (𝓝 0) := by
  have hl : LocallyIntegrable h := hh.locallyIntegrable (by norm_num)
  set am : Fin 3 → R3 → ℝ := fun m x => inner ℝ (a x) (unitE m)
  have ham2 : ∀ m, MemLp (am m) 2 volume := fun m => ha.inner_const _
  have ham2i : ∀ m, Integrable fun x => am m x ^ 2 := fun m => by
    simpa [sq_abs] using (ham2 m).norm.integrable_sq
  set u : Fin 3 → ℝ → R3 → ℝ := fun m T x => fderiv ℝ (molH T h) x (unitE m) - am m x
  have hu2 : ∀ m T, Integrable fun x => u m T x ^ 2 := by
    intro m T
    have hmem := ((memLp_molH_and_integral_sq_le T (ham2 m)).1).sub (ham2 m)
    have := hmem.norm.integrable_sq
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp [u, fderiv_molH_apply T hl hw, am, sq_abs]
  have hulim : ∀ m, Tendsto (fun T => ∫ x, u m T x ^ 2) atTop (𝓝 0) := by
    intro m
    have := tendsto_integral_sq_fderiv_molH_sub hl hw ha (unitE m)
    simpa [u, am, sq_abs] using this
  have hsq : ∀ m, Tendsto (fun T => ∫ x, |(u m T x + am m x) ^ 2 - am m x ^ 2|) atTop (𝓝 0) :=
    fun m => tendsto_integral_abs_sq_sub_sq (hu2 m) (ham2i m) (hulim m)
  set w : R3 → ℝ := fun x => ∑ m, am m x ^ 2
  have hwi : Integrable w := integrable_finsetSum _ fun m _ => ham2i m
  have h2 := tendsto_integral_exp_sub_mul hh hB hwi
  have hsqi : ∀ m T, Integrable fun x => |(u m T x + am m x) ^ 2 - am m x ^ 2| := by
    intro m T
    have hc : Continuous fun x => fderiv ℝ (molH T h) x (unitE m) :=
      ((contDiff_molH T hl (n := 1)).continuous_fderiv one_ne_zero).clm_apply continuous_const
    refine (((hu2 m T).add (ham2i m)).const_mul 2 |>.add (ham2i m)).mono'
      ((((hc.aestronglyMeasurable.sub (ham2 m).aestronglyMeasurable).add (ham2 m).aestronglyMeasurable).pow 2).sub
        ((ham2 m).aestronglyMeasurable.pow 2)).norm (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (u m T x - am m x)]
  have he1 : ∀ T, Integrable fun x => |Real.exp (2 * (h x - molH T h x)) - 1| * |w x| :=
    fun T => (hwi.abs.const_mul (Real.exp (4 * B) + 1)).mono'
      ((aesm_exp_sub hh T).norm.mul hwi.1.norm) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        refine (abs_sub _ _).trans ?_
        rw [abs_of_pos (Real.exp_pos _), abs_one]
        linarith [exp_two_sub_le hB T x])
  have hP : Tendsto (fun T => Real.exp (4 * B) *
      (∑ m, ∫ x, |(u m T x + am m x) ^ 2 - am m x ^ 2|) +
      ∫ x, |Real.exp (2 * (h x - molH T h x)) - 1| * |w x|) atTop (𝓝 0) := by
    simpa using ((tendsto_finsetSum Finset.univ fun m _ => hsq m).const_mul
      (Real.exp (4 * B))).add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hP
    (fun T => integral_nonneg fun _ => norm_nonneg _) fun T => ?_
  rw [← integral_finsetSum _ fun m _ => hsqi m T, ← integral_const_mul,
    ← integral_add ((integrable_finsetSum _ fun m _ => hsqi m T).const_mul _) (he1 T)]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (((integrable_finsetSum _ fun m _ => hsqi m T).const_mul _).add (he1 T))
    (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [coefV_exp T hl, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hu : ∀ m, u m T x + am m x = fderiv ℝ (molH T h) x (unitE m) := fun m => by
    simp only [u]; ring
  simp only [hu]
  set E := Real.exp (2 * (h x - molH T h x))
  have e : E * ∑ m, (fderiv ℝ (molH T h) x (unitE m)) ^ 2 - ∑ m, am m x ^ 2 =
      E * ∑ m, ((fderiv ℝ (molH T h) x (unitE m)) ^ 2 - am m x ^ 2) + (E - 1) * w x := by
    simp only [w, Finset.sum_sub_distrib]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact add_le_add (mul_le_mul (exp_two_sub_le hB T x) (Finset.abs_sum_le_sum_abs _ _)
    (abs_nonneg _) (Real.exp_pos _).le) le_rfl

end Limits

end MathlibExt.Analysis.Scattering.W12MollifiedLimits3D
