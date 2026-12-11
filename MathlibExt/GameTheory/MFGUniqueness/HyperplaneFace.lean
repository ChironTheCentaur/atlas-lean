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

end MathlibExt.GameTheory.MFGUniqueness
