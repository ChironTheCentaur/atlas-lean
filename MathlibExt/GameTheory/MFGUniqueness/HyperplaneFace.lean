/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.GameTheory.MFGUniqueness.HyperplanePotential

/-!
# The hyperplane potential: local Lipschitz bounds, continuity, the concrete face

Rung V3c, part 1. Off the face, the boundary potential `pot i 0 μ Y S g` of
`HyperplanePotential.lean` is locally Lipschitz in `(x, t)` jointly (`pot_lipschitz_near`), hence
jointly continuous on the open half-space `{xᵢ < R}` (`pot_continuousOn`): the space and time
derivatives are dominated by one constant times `‖g‖₁`, uniformly in `t`.

The concrete hyperplane potential `H_i^R` of the plan (`hypPot`) integrates the kernel against
`z(y, s)` over the face `{yᵢ = R} × [0, T]`, parametrised by `Fin.insertNth i R`; under the single
hypothesis that `z` restricted to the face is integrable it solves the heat equation, is nonnegative
for `z ≥ 0` and is continuous, all on `{xᵢ < R}` (`hypPot_heat_eq`, `hypPot_nonneg`,
`hypPot_continuousOn`).

Boundary values (rung V3c, part 2): the face kernel factorises as `k(R - xᵢ, τ) ∏ₘ Γ₁` on the face
(`kerD_faceY`); on a box × time window its mass is at least
`erf(η/(4√τ0))ⁿ ∫₀^{τ0} k(R - xᵢ, τ) dτ` (`face_mass_lower`, Fubini with time outside), which is close
to `1` for small `τ0` and then small `R - xᵢ`. Hence `H_i^R(x, t) ≥ z(y0, t0) - ε` near every face
point with `t0 > 0` at which `z` is continuous along the face slab, from inside and from `t ≤ T`
(`hypPot_face_lower`).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory Finset
open MathlibExt.Probability.FokkerPlanck

namespace MathlibExt.GameTheory.MFGUniqueness

variable {d : ℕ} {P : Type*} [MeasurableSpace P]

namespace FaceData

variable {i : Fin d} {R : ℝ} {μ : Measure P} {Y : P → Fin d → ℝ} {S : P → ℝ} {g : P → ℝ}

/-- Every potential `pot σ` is bounded by `C ‖g‖₁` near a point off the face. -/
lemma abs_pot_le (h : FaceData i R μ Y S g) {C : ℝ} {x : Fin d → ℝ}
    (hC : ∀ (σ : Fin d → Fin 3) p τ, |extP i σ (x - Y p) τ| ≤ C) (σ : Fin d → Fin 3) (t : ℝ) :
    |pot i σ μ Y S g x t| ≤ C * ∫ p, ‖g p‖ ∂μ := by
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (h.integrable.norm.const_mul C)
    (Eventually.of_forall fun p => ?_)
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC σ p _) (norm_nonneg _)

/-- **Local Lipschitz bound off the face**, jointly in `(x, t)`. -/
theorem pot_lipschitz_near (h : FaceData i R μ Y S g) {x0 : Fin d → ℝ} (hx : x0 i < R) :
    ∃ L, ∀ x ∈ Metric.ball x0 ((R - x0 i) / 2), ∀ t t0 : ℝ,
      |pot i (fun _ => 0) μ Y S g x t - pot i (fun _ => 0) μ Y S g x0 t0| ≤
        L * (‖x - x0‖ + |t - t0|) := by
  obtain ⟨C, hC0, hC⟩ := h.exists_bound hx
  set G := ∫ p, ‖g p‖ ∂μ
  have hG : 0 ≤ G := integral_nonneg fun p => norm_nonneg _
  have hB : ∀ x ∈ Metric.ball x0 ((R - x0 i) / 2), x i < R := by
    intro x hxb
    have := (norm_le_pi_norm (x - x0) i).trans_lt (mem_ball_iff_norm.mp hxb)
    rw [Pi.sub_apply] at this
    have := (abs_lt.mp ((Real.norm_eq_abs _).symm ▸ this)).2
    linarith
  have h0 : ∀ j : Fin d, ((fun _ => (0 : Fin 3)) : Fin d → Fin 3) j ≠ 2 := fun _ => by
    simp only; decide
  refine ⟨d * C * G, fun x hxb t t0 => ?_⟩
  -- space: mean value on the ball, at fixed time `t`
  have hspace : ‖pot i (fun _ => 0) μ Y S g x t - pot i (fun _ => 0) μ Y S g x0 t‖ ≤
      d * C * G * ‖x - x0‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun x => pot i (fun _ => 0) μ Y S g x t)
      (f' := fun x => ∫ p, g p • extD i (fun _ => 0) (x - Y p) (t - S p) ∂μ)
      (fun x hx' => (h.pot_hasFDerivAt h0 (hB x hx') t).2.hasFDerivWithinAt) (fun x' hx' => ?_)
      (convex_ball _ _) (Metric.mem_ball_self (by linarith)) hxb
    rw [show d * C * G = ∫ p, d * C * ‖g p‖ ∂μ by rw [integral_const_mul]]
    refine norm_integral_le_of_norm_le (h.integrable.norm.const_mul _)
      (Eventually.of_forall fun p => ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_extD_le_of i _ fun σ' => hC σ' x' hx' p _)
      (norm_nonneg _)
  -- time: mean value on the line, at the point `x0`
  have htime : ‖pot i (fun _ => 0) μ Y S g x0 t - pot i (fun _ => 0) μ Y S g x0 t0‖ ≤
      d * C * G * ‖t - t0‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ)
      (f := fun t => pot i (fun _ => 0) μ Y S g x0 t)
      (fun t _ => (h.pot_hasDerivAt_time hx t).hasDerivWithinAt) (fun t _ => ?_) convex_univ
      (mem_univ _) (mem_univ _)
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k, |pot i (Function.update (fun _ => (0 : Fin 3)) k 2) μ Y S g x0 t|
        ≤ ∑ _k : Fin d, C * G :=
          Finset.sum_le_sum fun k _ =>
            h.abs_pot_le (fun σ p τ => hC σ x0 (Metric.mem_ball_self (by linarith)) p τ) _ t
      _ = d * C * G := by simp [mul_assoc]
  rw [Real.norm_eq_abs] at hspace htime
  calc |pot i (fun _ => 0) μ Y S g x t - pot i (fun _ => 0) μ Y S g x0 t0|
      ≤ |pot i (fun _ => 0) μ Y S g x t - pot i (fun _ => 0) μ Y S g x0 t| +
        |pot i (fun _ => 0) μ Y S g x0 t - pot i (fun _ => 0) μ Y S g x0 t0| := abs_sub_le _ _ _
    _ ≤ d * C * G * ‖x - x0‖ + d * C * G * ‖t - t0‖ := add_le_add hspace htime
    _ = d * C * G * (‖x - x0‖ + |t - t0|) := by rw [Real.norm_eq_abs]; ring

/-- **Joint continuity** of the boundary potential on the open half-space `{xᵢ < R}`. -/
theorem pot_continuousAt (h : FaceData i R μ Y S g) {x0 : Fin d → ℝ} (hx : x0 i < R) (t0 : ℝ) :
    ContinuousAt (fun q : (Fin d → ℝ) × ℝ => pot i (fun _ => 0) μ Y S g q.1 q.2) (x0, t0) := by
  obtain ⟨L, hL⟩ := h.pot_lipschitz_near hx
  refine continuousAt_of_locally_lipschitz (r := (R - x0 i) / 2) (by linarith) (2 * L)
    fun q hq => ?_
  have h1 : dist q.1 x0 < (R - x0 i) / 2 := lt_of_le_of_lt (le_max_left _ _) hq
  have hd1 : ‖q.1 - x0‖ ≤ dist q (x0, t0) := by
    rw [← dist_eq_norm]; exact le_max_left _ _
  have hd2 : |q.2 - t0| ≤ dist q (x0, t0) := by
    rw [← Real.dist_eq]; exact le_max_right _ _
  have key := hL q.1 h1 q.2 t0
  rw [Real.dist_eq]
  have hL0 : 0 ≤ L := by
    have := hL x0 (Metric.mem_ball_self (by linarith)) (t0 + 1) t0
    have h3 : (0 : ℝ) ≤ ‖x0 - x0‖ + |t0 + 1 - t0| := by positivity
    have h4 : ‖x0 - x0‖ + |t0 + 1 - t0| = 1 := by simp
    rw [h4] at this; linarith [abs_nonneg (pot i (fun _ => 0) μ Y S g x0 (t0 + 1) -
      pot i (fun _ => 0) μ Y S g x0 t0)]
  calc |pot i (fun _ => 0) μ Y S g q.1 q.2 - pot i (fun _ => 0) μ Y S g x0 t0|
      ≤ L * (‖q.1 - x0‖ + |q.2 - t0|) := key
    _ ≤ L * (dist q (x0, t0) + dist q (x0, t0)) := by gcongr
    _ = 2 * L * dist q (x0, t0) := by ring

theorem pot_continuousOn (h : FaceData i R μ Y S g) :
    ContinuousOn (fun q : (Fin d → ℝ) × ℝ => pot i (fun _ => 0) μ Y S g q.1 q.2)
      {q | q.1 i < R} :=
  fun q hq => (h.pot_continuousAt hq q.2).continuousWithinAt

end FaceData

/-! ### The concrete hyperplane potential -/

section Hyperplane

variable {n : ℕ}

/-- The face `{yᵢ = R}` parametrised by `ℝⁿ`. -/
noncomputable def faceY (i : Fin (n + 1)) (R : ℝ) (p : (Fin n → ℝ) × ℝ) : Fin (n + 1) → ℝ :=
  Fin.insertNth (α := fun _ => ℝ) i R p.1

/-- The face measure on `{yᵢ = R} × [0, T]` (in the parameters `(y', s)`). -/
noncomputable def faceMeasure (T : ℝ) : Measure ((Fin n → ℝ) × ℝ) :=
  (volume : Measure ((Fin n → ℝ) × ℝ)).restrict (univ ×ˢ Icc 0 T)

/-- **The hyperplane potential**
`H_i^R(x, t) = ∫₀ᵀ ∫_{ℝⁿ} Kᵢ(x - (y', R)ᵢ, t - s) z((y', R)ᵢ, s) dy' ds`, the kernel being extended by
zero for `s ≥ t`. -/
noncomputable def hypPot (i : Fin (n + 1)) (R T : ℝ) (z : (Fin (n + 1) → ℝ) → ℝ → ℝ)
    (x : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  pot i (fun _ => 0) (faceMeasure T) (faceY i R) Prod.snd (fun p => z (faceY i R p) p.2) x t

lemma faceY_apply_self (i : Fin (n + 1)) (R : ℝ) (p : (Fin n → ℝ) × ℝ) : faceY i R p i = R := by
  simp [faceY]

lemma continuous_faceY (i : Fin (n + 1)) (R : ℝ) : Continuous (faceY (n := n) i R) := by
  unfold faceY; fun_prop

/-- The single hypothesis: `z` is integrable on the face `{yᵢ = R} × [0, T]`. -/
def FaceIntegrable (i : Fin (n + 1)) (R T : ℝ) (z : (Fin (n + 1) → ℝ) → ℝ → ℝ) : Prop :=
  Integrable (fun p => z (faceY i R p) p.2) (faceMeasure T)

lemma faceData_hyp {i : Fin (n + 1)} {R T : ℝ} {z : (Fin (n + 1) → ℝ) → ℝ → ℝ}
    (hz : FaceIntegrable i R T z) :
    FaceData i R (faceMeasure T) (faceY i R) Prod.snd (fun p => z (faceY i R p) p.2) where
  measurable_Y := (continuous_faceY i R).measurable
  measurable_S := measurable_snd
  face := faceY_apply_self i R
  integrable := hz

variable {i : Fin (n + 1)} {R T : ℝ} {z : (Fin (n + 1) → ℝ) → ℝ → ℝ}

/-- `H_i^R` solves the heat equation on `{xᵢ < R}`, at every time. -/
theorem hypPot_heat_eq (hz : FaceIntegrable i R T z) {x : Fin (n + 1) → ℝ} (hx : x i < R)
    (t : ℝ) :
    deriv (fun t => hypPot i R T z x t) t = divergence (grad fun x => hypPot i R T z x t) x :=
  (faceData_hyp hz).pot_heat_eq hx t

/-- `H_i^R ≥ 0` on `{xᵢ ≤ R}` when `z ≥ 0` on the face. -/
theorem hypPot_nonneg (hz : FaceIntegrable i R T z) (hz0 : ∀ y s, y i = R → 0 ≤ z y s)
    {x : Fin (n + 1) → ℝ} (hx : x i ≤ R) (t : ℝ) : 0 ≤ hypPot i R T z x t :=
  (faceData_hyp hz).pot_nonneg
    (Eventually.of_forall fun p => hz0 _ _ (faceY_apply_self i R p)) hx t

/-- `H_i^R` is jointly continuous on `{xᵢ < R}`. -/
theorem hypPot_continuousOn (hz : FaceIntegrable i R T z) :
    ContinuousOn (fun q : (Fin (n + 1) → ℝ) × ℝ => hypPot i R T z q.1 q.2) {q | q.1 i < R} :=
  (faceData_hyp hz).pot_continuousOn

/-- `H_i^R` is differentiable in `x` on `{xᵢ < R}`, with `∂ₖ∂ₖ H = ` the potential of `∂ₖ²Kᵢ`. -/
theorem hypPot_differentiableAt (hz : FaceIntegrable i R T z) {x : Fin (n + 1) → ℝ}
    (hx : x i < R) (t : ℝ) : DifferentiableAt ℝ (fun x => hypPot i R T z x t) x :=
  (faceData_hyp hz).pot_differentiableAt (fun _ => by decide) hx t

/-- `H_i^R` is differentiable in `t` on `{xᵢ < R}`. -/
theorem hypPot_differentiableAt_time (hz : FaceIntegrable i R T z) {x : Fin (n + 1) → ℝ}
    (hx : x i < R) (t : ℝ) : DifferentiableAt ℝ (fun t => hypPot i R T z x t) t :=
  ((faceData_hyp hz).pot_hasDerivAt_time hx t).differentiableAt

end Hyperplane

/-! ### Gaussian window mass (towards boundary attainment) -/

/-- `u ↦ erf(u/(2√τ))` is an antiderivative of `2 Γ₁(u, τ)`. -/
lemma hasDerivAt_erfLike_heat {τ : ℝ} (hτ : 0 < τ) (u : ℝ) :
    HasDerivAt (fun u => erfLike (u / (2 * √τ))) (2 * heat1 u τ) u := by
  have hs : 0 < √τ := Real.sqrt_pos.mpr hτ
  have h1 : HasDerivAt (fun u : ℝ => u / (2 * √τ)) (1 / (2 * √τ)) u :=
    (hasDerivAt_id u).div_const _
  refine ((hasDerivAt_erfLike _).comp u h1).congr_deriv ?_
  unfold heat1
  have h := Real.sq_sqrt hτ.le
  have hpi : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have he : -(u / (2 * √τ)) ^ 2 = -u ^ 2 / (4 * τ) := by
    field_simp; rw [h]; ring
  rw [he]
  field_simp

/-- **Window mass of `Γ₁`**: `∫_{-c}^{c} Γ₁(u, τ) du = erf(c/(2√τ))`. -/
theorem integral_heat1_window {τ : ℝ} (hτ : 0 < τ) (c : ℝ) :
    ∫ u in (-c)..c, heat1 u τ = erfLike (c / (2 * √τ)) := by
  have hc : Continuous fun u => heat1 u τ := by unfold heat1; fun_prop
  have hF : ∀ u, HasDerivAt (fun u => erfLike (u / (2 * √τ))) (2 * heat1 u τ) u :=
    hasDerivAt_erfLike_heat hτ
  have h2 : ∫ u in (-c)..c, 2 * heat1 u τ = erfLike (c / (2 * √τ)) - erfLike (-c / (2 * √τ)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hF u)
      ((hc.const_smul (2 : ℝ)).intervalIntegrable _ _)
  have hodd : ∀ x, erfLike (-x) = -erfLike x := by
    intro x; unfold erfLike
    have : ∫ v in (0 : ℝ)..(-x), exp (-v ^ 2) = -∫ v in (0 : ℝ)..x, exp (-v ^ 2) := by
      have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := x) (fun v => exp (-v ^ 2))
      simp only [neg_sq, neg_zero] at h1
      rw [h1, intervalIntegral.integral_symm (-x) 0]
    rw [this]; ring
  rw [intervalIntegral.integral_const_mul, neg_div, hodd] at h2
  linarith

/-- A window of half-width `η` around `y0` carries `Γ₁`-mass at least `erf(η/(4√τ))` from every
centre `x` with `|x - y0| ≤ η/2`. -/
theorem heat1_window_lower {τ η x y0 : ℝ} (hτ : 0 < τ) (hη : 0 ≤ η) (hx : |x - y0| ≤ η / 2) :
    erfLike (η / 2 / (2 * √τ)) ≤ ∫ y in (y0 - η)..(y0 + η), heat1 (x - y) τ := by
  have hc : Continuous fun u => heat1 u τ := by unfold heat1; fun_prop
  -- change variables `u = x - y`
  have hsub : ∫ y in (y0 - η)..(y0 + η), heat1 (x - y) τ =
      ∫ u in (x - (y0 + η))..(x - (y0 - η)), heat1 u τ := by
    rw [intervalIntegral.integral_comp_sub_left (fun u => heat1 u τ) x]
  rw [hsub, ← integral_heat1_window hτ (η / 2)]
  rw [abs_le] at hx
  refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
    (Eventually.of_forall fun u => heat1_nonneg u τ) (hc.intervalIntegrable _ _)

/-- The window mass tends to `1` as `τ → 0+`. -/
theorem tendsto_erfLike_window {c : ℝ} (hc : 0 < c) :
    Tendsto (fun τ => erfLike (c / (2 * √τ))) (𝓝[>] 0) (𝓝 1) := by
  have hsq : Tendsto (fun τ : ℝ => √τ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := (Real.continuous_sqrt.tendsto 0)
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ hτ using Real.sqrt_pos.mpr hτ
  have hinf : Tendsto (fun τ : ℝ => c / (2 * √τ)) (𝓝[>] 0) atTop := by
    have := (tendsto_inv_nhdsGT_zero.comp hsq).const_mul_atTop (show 0 < c / 2 by positivity)
    refine this.congr fun τ => ?_
    simp [Function.comp]
    ring
  exact tendsto_erfLike_atTop.comp hinf

lemma erfLike_monotone : Monotone erfLike := by
  refine monotone_of_deriv_nonneg (fun x => (hasDerivAt_erfLike x).differentiableAt) fun x => ?_
  rw [(hasDerivAt_erfLike x).deriv]
  have : 0 ≤ 2 / √π := by positivity
  positivity

/-- The window mass only grows as `τ` decreases. -/
lemma erfLike_window_anti {c τ τ0 : ℝ} (hc : 0 ≤ c) (hτ : 0 < τ) (hτ0 : τ ≤ τ0) :
    erfLike (c / (2 * √τ0)) ≤ erfLike (c / (2 * √τ)) := by
  refine erfLike_monotone (div_le_div_of_nonneg_left hc (by positivity) ?_)
  gcongr

/-! ### The kernel on the face, factorised -/

section Hyperplane2

variable {n : ℕ}

/-- On the face, `Kᵢ(x - (y', R)ᵢ, τ) = k(R - xᵢ, τ) ∏ₘ Γ₁(x_{succAbove m} - y'ₘ, τ)`. -/
lemma kerD_faceY (i : Fin (n + 1)) (R : ℝ) (x : Fin (n + 1) → ℝ) (p : (Fin n → ℝ) × ℝ) (τ : ℝ) :
    kerD i (x - faceY i R p) τ =
      bdryK (R - x i) τ * ∏ m, heat1 (x (i.succAbove m) - p.1 m) τ := by
  unfold kerD
  rw [Fin.prod_univ_succAbove _ i]
  congr 1
  · simp [kerProf, bdryKr, faceY]
  · refine Finset.prod_congr rfl fun m _ => ?_
    simp [kerProf, faceY]

/-- The `y'`-integral of the Gaussian factor over a box is the product of the window masses. -/
lemma integral_box_heat (u c : Fin n → ℝ) (η τ : ℝ) :
    ∫ y in univ.pi (fun m => Ioo (c m - η) (c m + η)), ∏ m, heat1 (u m - y m) τ =
      ∏ m, ∫ y in Ioo (c m - η) (c m + η), heat1 (u m - y) τ := by
  rw [volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun m y => heat1 (u m - y) τ)

/-- A window of half-width `η` centred `η/2`-close to `u` carries `Γ₁`-mass at least
`erf(η/(4√τ0))` for every `0 < τ ≤ τ0` (set-integral form). -/
lemma window_lower_Ioo {u c η τ τ0 : ℝ} (hη : 0 ≤ η) (hτ : 0 < τ) (hτ0 : τ ≤ τ0)
    (hu : |u - c| ≤ η / 2) :
    erfLike (η / 2 / (2 * √τ0)) ≤ ∫ y in Ioo (c - η) (c + η), heat1 (u - y) τ := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  exact (erfLike_window_anti (by linarith) hτ hτ0).trans (heat1_window_lower hτ hη hu)

/-- **Mass of the face kernel on a box × time window.** -/
theorem face_mass_lower (i : Fin (n + 1)) (R : ℝ) {x : Fin (n + 1) → ℝ} (hx : x i < R)
    (c : Fin n → ℝ) {η τ0 t : ℝ} (hη : 0 < η) (hτ0 : 0 < τ0)
    (hu : ∀ m, |x (i.succAbove m) - c m| ≤ η / 2) :
    erfLike (η / 2 / (2 * √τ0)) ^ n * ∫ τ in (0 : ℝ)..τ0, bdryK (R - x i) τ ≤
      ∫ p in (univ.pi fun m => Ioo (c m - η) (c m + η)) ×ˢ Ico (t - τ0) t,
        extP i (fun _ => 0) (x - faceY i R p) (t - p.2) := by
  classical
  set B : Set (Fin n → ℝ) := univ.pi fun m => Ioo (c m - η) (c m + η) with hB
  set I : Set ℝ := Ico (t - τ0) t with hI
  set w := erfLike (η / 2 / (2 * √τ0)) with hw
  have hw0 : 0 ≤ w := erfLike_nonneg (by positivity)
  set F : (Fin n → ℝ) × ℝ → ℝ := fun p => extP i (fun _ => 0) (x - faceY i R p) (t - p.2) with hF
  -- finiteness of the box
  have hBfin : volume B ≠ ⊤ := by
    rw [hB, volume_pi, Measure.pi_pi]
    exact (ENNReal.prod_lt_top fun m _ => measure_Ioo_lt_top).ne
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hBfin
  have : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr measure_Ico_lt_top.ne
  -- boundedness and measurability of the integrand
  have hR : 0 < R - x i := sub_pos.mpr hx
  obtain ⟨C, -, hC⟩ := extP_bound i (δ := R - x i) (A := R - x i) hR
  have hzi : ∀ p, |(x - faceY i R p) i| = R - x i := fun p => by
    rw [Pi.sub_apply, faceY_apply_self, abs_of_neg (by linarith)]; ring
  have hFm : Measurable F := by
    have h1 : Measurable fun p : (Fin n → ℝ) × ℝ => (x - faceY i R p, t - p.2) :=
      ((continuous_const.sub (continuous_faceY i R)).measurable).prodMk
        (measurable_const.sub measurable_snd)
    exact (measurable_extP i _).comp h1
  have hInt : Integrable F ((volume.restrict B).prod (volume.restrict I)) :=
    Integrable.of_bound hFm.aestronglyMeasurable C
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs]; exact hC _ _ _ (hzi p).ge (hzi p).le)
  -- Fubini, time outside
  have hset : ∫ p in B ×ˢ I, F p = ∫ s in I, ∫ y in B, F (y, s) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact integral_prod_symm F hInt
  rw [hset]
  -- pointwise lower bound of the inner integral
  have hinner : ∀ s ∈ I, bdryK (R - x i) (t - s) * w ^ n ≤ ∫ y in B, F (y, s) := by
    intro s hs
    have hτ : 0 < t - s := sub_pos.mpr hs.2
    have hτ0' : t - s ≤ τ0 := by linarith [hs.1]
    have heq : ∀ y, F (y, s) = bdryK (R - x i) (t - s) *
        ∏ m, heat1 (x (i.succAbove m) - y m) (t - s) := fun y => by
      simp only [hF]
      rw [extP_zero_eq i _ hτ, kerD_faceY]
    simp_rw [heq]
    rw [integral_const_mul, hB, integral_box_heat]
    have hk : 0 ≤ bdryK (R - x i) (t - s) := bdryK_nonneg hR.le hτ.le
    refine mul_le_mul_of_nonneg_left ?_ hk
    calc w ^ n = ∏ _m : Fin n, w := by simp
      _ ≤ ∏ m, ∫ y in Ioo (c m - η) (c m + η), heat1 (x (i.succAbove m) - y) (t - s) :=
          Finset.prod_le_prod₀ (fun _ _ => hw0) fun m _ =>
            window_lower_Ioo hη.le hτ hτ0' (hu m)
  have hmono : ∫ s in I, bdryK (R - x i) (t - s) * w ^ n ≤ ∫ s in I, ∫ y in B, F (y, s) := by
    refine integral_mono_of_nonneg ?_ hInt.integral_prod_right ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
      exact mul_nonneg (bdryK_nonneg hR.le (sub_pos.mpr hs.2).le) (pow_nonneg hw0 n)
    · filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs using hinner s hs
  refine le_trans (le_of_eq ?_) hmono
  rw [integral_mul_const, mul_comm, hI, integral_Ico_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_sub_left (fun τ => bdryK (R - x i) τ) t]
  simp

/-- **Boundary attainment (lower half).** If `z ≥ 0` on the face and `z` restricted to the face slab
`{yᵢ = R} × [0, T]` is continuous at `(y0, t0)` with `0 < t0`, then `H_i^R(x, t) ≥ z(y0, t0) - ε`
for all `(x, t)` near `(y0, t0)` with `xᵢ < R` and `t ≤ T`. -/
theorem hypPot_face_lower {i : Fin (n + 1)} {R T : ℝ} {z : (Fin (n + 1) → ℝ) → ℝ → ℝ}
    (hz : FaceIntegrable i R T z) (hz0 : ∀ y s, y i = R → 0 ≤ z y s)
    {p0 : (Fin n → ℝ) × ℝ} (ht0 : 0 < p0.2)
    (hcont : ContinuousWithinAt (fun p => z (faceY i R p) p.2) (univ ×ˢ Icc 0 T) p0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 (faceY i R p0, p0.2), q.1 i < R → q.2 ≤ T →
      z (faceY i R p0) p0.2 - ε ≤ hypPot i R T z q.1 q.2 := by
  classical
  set z0 := z (faceY i R p0) p0.2 with hz0def
  set g : (Fin n → ℝ) × ℝ → ℝ := fun p => z (faceY i R p) p.2 with hg
  set t0 := p0.2 with ht0def
  -- trivial case
  by_cases hsmall : z0 ≤ ε
  · refine Eventually.of_forall fun q hq _ => ?_
    have := hypPot_nonneg hz hz0 hq.le q.2
    linarith
  replace hsmall : ε < z0 := not_le.mp hsmall
  have hz0pos : 0 < z0 := hε.trans hsmall
  set δ := ε / (4 * z0) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by rw [hδ, div_lt_one (by positivity)]; linarith
  set c := z0 - ε / 2 with hc
  have hc0 : 0 < c := by linarith
  -- step 1: continuity
  obtain ⟨ρ, hρ, hρg⟩ := Metric.continuousWithinAt_iff.mp hcont (ε / 2) (by positivity)
  set η := ρ / 2 with hη
  have hη0 : 0 < η := by positivity
  -- step 2: τ0 from the window mass
  have hwin := tendsto_erfLike_window (c := η / 2) (by positivity)
  have hev1 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 1 - δ / (n + 1) < erfLike (η / 2 / (2 * √τ)) :=
    hwin.eventually (lt_mem_nhds (by
      have : 0 < δ / (n + 1) := by positivity
      linarith))
  have hm : 0 < min (η / 2) (t0 / 2) := lt_min (by positivity) (by positivity)
  obtain ⟨τ0, hτ0w, hτ0m⟩ := (hev1.and (Ioo_mem_nhdsGT hm)).exists
  have hτ0 : 0 < τ0 := hτ0m.1
  have hτ0η : τ0 < η / 2 := lt_of_lt_of_le hτ0m.2 (min_le_left _ _)
  have hτ0t : τ0 < t0 / 2 := lt_of_lt_of_le hτ0m.2 (min_le_right _ _)
  set w := erfLike (η / 2 / (2 * √τ0)) with hw
  have hw0 : 0 ≤ w := erfLike_nonneg (by positivity)
  have hwn : 1 - δ ≤ w ^ n := by
    have hb := one_add_mul_le_pow (a := w - 1) (by linarith) n
    rw [add_sub_cancel] at hb
    have : (n : ℝ) * (w - 1) ≥ -δ := by
      have h1 : w - 1 > -(δ / (n + 1)) := by linarith
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h2 : (n : ℝ) * (w - 1) ≥ (n : ℝ) * -(δ / (n + 1)) :=
        mul_le_mul_of_nonneg_left h1.le hn0
      have h3 : (n : ℝ) * -(δ / (n + 1)) ≥ -δ := by
        have : (n : ℝ) * (δ / (n + 1)) ≤ δ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
        linarith [mul_neg (n : ℝ) (δ / (n + 1))]
      linarith
    linarith
  -- step 3: a0 from the time mass
  have hmass := tendsto_integral_bdryK hτ0
  have hev2 : ∀ᶠ a in 𝓝[>] (0 : ℝ), 1 - δ < ∫ τ in (0 : ℝ)..τ0, bdryK a τ :=
    hmass.eventually (lt_mem_nhds (by linarith))
  obtain ⟨a0, ha0, ha0P⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev2)
  -- step 4: the neighbourhood
  set r := min (min (η / 2) a0) (t0 / 2) with hr
  have hr0 : 0 < r := lt_min (lt_min (by positivity) ha0) (by positivity)
  filter_upwards [Metric.ball_mem_nhds _ hr0] with q hq hqi hqT
  obtain ⟨x, t⟩ := q
  simp only at hqi hqT ⊢
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq
  obtain ⟨hqx, hqt⟩ := hq
  rw [Real.dist_eq] at hqt
  have hr1 : r ≤ η / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hr2 : r ≤ a0 := (min_le_left _ _).trans (min_le_right _ _)
  have hr3 : r ≤ t0 / 2 := min_le_right _ _
  -- the coordinates
  have hy0i : faceY i R p0 i = R := faceY_apply_self i R p0
  have hy0m : ∀ m, faceY i R p0 (i.succAbove m) = p0.1 m := fun m => by simp [faceY]
  have hcoord : ∀ j, |x j - faceY i R p0 j| < r := fun j => by
    rw [← Real.dist_eq]; exact (dist_le_pi_dist x (faceY i R p0) j).trans_lt hqx
  have hu : ∀ m, |x (i.succAbove m) - p0.1 m| ≤ η / 2 := fun m => by
    have := hcoord (i.succAbove m); rw [hy0m] at this; linarith
  have ha : R - x i < a0 := by
    have := hcoord i; rw [hy0i, abs_sub_comm, abs_of_pos (by linarith)] at this; linarith
  have hM : 1 - δ < ∫ τ in (0 : ℝ)..τ0, bdryK (R - x i) τ := by
    refine ha0P ?_ (show R - x i ∈ Set.Ioi 0 from sub_pos.mpr hqi)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; exact ha
  -- the set `A`
  set B : Set (Fin n → ℝ) := Set.univ.pi fun m => Ioo (p0.1 m - η) (p0.1 m + η) with hB
  set A := B ×ˢ Ico (t - τ0) t with hA
  have hAm : MeasurableSet A :=
    (MeasurableSet.univ_pi fun m => measurableSet_Ioo).prod measurableSet_Ico
  have hAsub : A ⊆ Set.univ ×ˢ Icc 0 T := by
    rintro ⟨y, s⟩ ⟨-, hs1, hs2⟩
    refine ⟨Set.mem_univ _, ?_, ?_⟩ <;> linarith [abs_lt.mp hqt]
  have hgA : ∀ p ∈ A, c ≤ g p := by
    rintro ⟨y, s⟩ ⟨hy, hs1, hs2⟩
    have hp : dist (y, s) p0 < ρ := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · refine (dist_pi_lt_iff (by positivity)).mpr fun m => ?_
        have := hy m (Set.mem_univ m)
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [this.1, this.2]
      · rw [Real.dist_eq, abs_lt]; constructor <;> linarith [abs_lt.mp hqt]
    have := hρg (hAsub ⟨hy, hs1, hs2⟩) hp
    rw [Real.dist_eq, abs_lt] at this
    simp only [hg]; linarith [this.1]
  -- the integral
  have hfd := faceData_hyp hz
  have hFint := hfd.integrable_extP (fun _ => 0) hqi t
  have hFnn : ∀ p, 0 ≤ extP i (fun _ => 0) (x - faceY i R p) (t - p.2) * g p := fun p =>
    mul_nonneg (extP_zero_nonneg i (by rw [Pi.sub_apply, faceY_apply_self]; linarith) _)
      (hz0 _ _ (faceY_apply_self i R p))
  have hstep1 : ∫ p in A, extP i (fun _ => 0) (x - faceY i R p) (t - p.2) * g p ≤
      hypPot i R T z x t := by
    unfold hypPot pot
    have := setIntegral_le_integral (s := A) hFint (Eventually.of_forall hFnn)
    rwa [faceMeasure, Measure.restrict_restrict hAm, inter_eq_self_of_subset_left hAsub] at this
  have hstep2 : c * ∫ p in A, extP i (fun _ => 0) (x - faceY i R p) (t - p.2) ≤
      ∫ p in A, extP i (fun _ => 0) (x - faceY i R p) (t - p.2) * g p := by
    rw [← integral_const_mul]
    have hFintA : Integrable (fun p => extP i (fun _ => 0) (x - faceY i R p) (t - p.2) * g p)
        (volume.restrict A) := by
      have := hFint.restrict (s := A)
      rwa [faceMeasure, Measure.restrict_restrict hAm, inter_eq_self_of_subset_left hAsub] at this
    refine integral_mono_of_nonneg ?_ hFintA ?_
    · exact Eventually.of_forall fun p =>
        mul_nonneg hc0.le (extP_zero_nonneg i (by rw [Pi.sub_apply, faceY_apply_self]; linarith) _)
    · filter_upwards [ae_restrict_mem hAm] with p hp
      rw [mul_comm c]
      exact mul_le_mul_of_nonneg_left (hgA p hp)
        (extP_zero_nonneg i (by rw [Pi.sub_apply, faceY_apply_self]; linarith) _)
  have hstep3 := face_mass_lower i R hqi p0.1 (t := t) hη0 hτ0 hu
  -- combine
  have hprod : (1 - δ) * (1 - δ) ≤ w ^ n * ∫ τ in (0 : ℝ)..τ0, bdryK (R - x i) τ :=
    mul_le_mul hwn hM.le (by linarith) (pow_nonneg hw0 n)
  have hfin : z0 - ε ≤ c * ((1 - δ) * (1 - δ)) := by
    have h2 : c * ((1 - δ) * (1 - δ)) ≥ c * (1 - 2 * δ) := by
      apply mul_le_mul_of_nonneg_left _ hc0.le; nlinarith
    have h3 : c * (1 - 2 * δ) ≥ z0 - ε := by
      have : c * δ ≤ z0 * δ := mul_le_mul_of_nonneg_right (by linarith) hδ0.le
      have hzd : z0 * δ = ε / 4 := by rw [hδ]; field_simp
      nlinarith
    linarith
  calc z0 - ε ≤ c * ((1 - δ) * (1 - δ)) := hfin
    _ ≤ c * (w ^ n * ∫ τ in (0 : ℝ)..τ0, bdryK (R - x i) τ) :=
        mul_le_mul_of_nonneg_left hprod hc0.le
    _ ≤ c * ∫ p in A, extP i (fun _ => 0) (x - faceY i R p) (t - p.2) :=
        mul_le_mul_of_nonneg_left hstep3 hc0.le
    _ ≤ _ := hstep2
    _ ≤ _ := hstep1

end Hyperplane2

end MathlibExt.GameTheory.MFGUniqueness
