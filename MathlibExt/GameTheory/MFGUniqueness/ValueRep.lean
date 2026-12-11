/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.GameTheory.MFGUniqueness.DuhamelTime
public import MathlibExt.GameTheory.MFGUniqueness.WassersteinCont
public import MathlibExt.GameTheory.MFGUniqueness.TimeIdentity
public import MathlibExt.GameTheory.MFGUniqueness.Uniqueness

/-!
# Identification of the value function by Duhamel's formula (rung V6, `u`-side)

For a classical MFG solution `(u, m)` under the Wanted's hypotheses, the Cole–Hopf transform
`φ = e^{-u/2}` solves the LINEAR backward equation `-∂ₜφ - Δφ = h`, `h = -(F(·, μ t)/2) φ`
(from `-∂ₜu - Δu + |∇u|²/2 = F`). The source `h` is bounded, jointly continuous (V5:
`t ↦ μ t` is `W₁`-continuous) and Lipschitz in `x` (`|∇u| ≤ B`, `F` Lipschitz in `x`), so
`DuhamelSource` holds, and for every `0 < T' ≤ T`

  `φ(x, t) = P_{T'-t} φ(·, T')(x) + ∫_{(t, T']} P_{s-t} h(·, s)(x) ds`  on `ℝᵈ × [0, T']`

(`colePhi_eq_rep`), by the maximum principle `eq_zero_of_backward_eq` (drift `0`) applied to
the difference. The right side has explicit second-derivative bounds away from `T'`, so `∂ₜu`
is bounded on every `ℝᵈ × [a, b]` with `0 < a ≤ b < T` (`abs_deriv_sol_u_le`), and

* `timeDerivLocallyIntegrable_u_of_wanted`: the named Prop `TimeDerivLocallyIntegrable T u`
  holds for every solution under the Wanted's hypotheses (dimension `n + 1`).

This discharges the two `u`-hypotheses of
`isMFGClassicalSolution_unique_of_timeDerivLocallyIntegrable`.
-/

@[expose] public section

open Real Set Filter Topology Metric MeasureTheory
open scoped ContDiff
open MathlibExt.Probability.FokkerPlanck MathlibExt.GameTheory.MeanFieldGameSystem
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace MathlibExt.GameTheory.MFGUniqueness

variable {d : ℕ}

/-! ### Mean value bounds -/

theorem fderiv_apply_eq_sum_pderiv {f : (Fin d → ℝ) → ℝ} (x v : Fin d → ℝ) :
    fderiv ℝ f x v = ∑ i, v i * pderiv i f x := by
  have hv : v = ∑ i, v i • (Pi.single i (1 : ℝ) : Fin d → ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, pderiv]

theorem norm_fderiv_le_of_norm_grad_le {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (h : ‖grad f x‖ ≤ B) : ‖fderiv ℝ f x‖ ≤ d * B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [fderiv_apply_eq_sum_pderiv, Real.norm_eq_abs]
  calc |∑ i, v i * pderiv i f x| ≤ ∑ i, |v i * pderiv i f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, ‖v‖ * B := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        have h1 : |v i| ≤ ‖v‖ := by
          have := norm_le_pi_norm v i
          rwa [Real.norm_eq_abs] at this
        have h2 : |pderiv i f x| ≤ B := by
          have := norm_le_pi_norm (grad f x) i
          rw [Real.norm_eq_abs] at this
          exact this.trans h
        exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
    _ = d * B * ‖v‖ := by simp; ring

/-- A gradient bound `‖∇f‖ ≤ B` (sup norm) makes `f` `dB`-Lipschitz (sup norm). -/
theorem abs_sub_le_of_norm_grad_le {f : (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ x, ‖grad f x‖ ≤ B) (y y' : Fin d → ℝ) :
    |f y - f y'| ≤ d * B * ‖y - y'‖ := by
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ) (fun x _ => hf x)
    (fun x _ => norm_fderiv_le_of_norm_grad_le hB (h x)) convex_univ (mem_univ y') (mem_univ y)
  simpa [Real.norm_eq_abs] using this

theorem abs_exp_sub_exp_le {a b c : ℝ} (ha : a ≤ c) (hb : b ≤ c) :
    |exp a - exp b| ≤ exp c * |a - b| := by
  have := (convex_Iic c).norm_image_sub_le_of_norm_deriv_le (f := exp) (C := exp c)
    (fun x _ => differentiableAt_exp) (fun x hx => by
      rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (exp_pos x)]
      exact exp_le_exp.2 hx) hb ha
  simpa [Real.norm_eq_abs] using this

theorem divergence_grad_add {U1 U2 : (Fin d → ℝ) → ℝ} (h1 : ContDiff ℝ 2 U1)
    (h2 : ContDiff ℝ 2 U2) (x : Fin d → ℝ) :
    divergence (grad fun y => U1 y + U2 y) x = divergence (grad U1) x + divergence (grad U2) x := by
  simp only [divergence, grad]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (fun z => pderiv i (fun y => U1 y + U2 y) z) = fun z => pderiv i U1 z + pderiv i U2 z :=
    funext fun z => by
      simp [pderiv, fderiv_fun_add ((h1.differentiable (by norm_num)) z)
        ((h2.differentiable (by norm_num)) z)]
  rw [e, pderiv, fderiv_fun_add ((contDiff_pderiv (n := 1) i h1).differentiable (by norm_num) x)
    ((contDiff_pderiv (n := 1) i h2).differentiable (by norm_num) x)]
  rfl

/-! ### The Cole–Hopf value transform -/

/-- `φ = e^{-u/2}`. -/
noncomputable def colePhi (u : (Fin d → ℝ) → ℝ → ℝ) (x : Fin d → ℝ) (t : ℝ) : ℝ :=
  exp (-u x t / 2)

theorem colePhi_pos (u : (Fin d → ℝ) → ℝ → ℝ) (x : Fin d → ℝ) (t : ℝ) : 0 < colePhi u x t :=
  exp_pos _

/-- The Duhamel source of the `φ`-equation, time clamped to `[0, T']`. -/
noncomputable def srcU (F : (Fin d → ℝ) → ProbabilityMeasure (Fin d → ℝ) → ℝ)
    (μ : ℝ → ProbabilityMeasure (Fin d → ℝ)) (u : (Fin d → ℝ) → ℝ → ℝ) (T' : ℝ)
    (y : Fin d → ℝ) (s : ℝ) : ℝ :=
  -(F y (μ (clampT T' s)) / 2) * colePhi u y (clampT T' s)

/-- The Duhamel representation `P_{T'-t} φ(T') + ∫_{(t,T']} P_{s-t} h(s) ds`. -/
noncomputable def phiRep (F : (Fin d → ℝ) → ProbabilityMeasure (Fin d → ℝ) → ℝ)
    (μ : ℝ → ProbabilityMeasure (Fin d → ℝ)) (u : (Fin d → ℝ) → ℝ → ℝ) (T' : ℝ)
    (x : Fin d → ℝ) (t : ℝ) : ℝ :=
  terminalTerm (fun y => colePhi u y T') T' x t + duhamel (srcU F μ u T') T' x t

section Sol

variable {n : ℕ} {F G : (Fin (n + 1) → ℝ) → ProbabilityMeasure (Fin (n + 1) → ℝ) → ℝ}
  {m₀ : (Fin (n + 1) → ℝ) → ℝ} {T : ℝ} {u m : (Fin (n + 1) → ℝ) → ℝ → ℝ}
  {μ : ℝ → ProbabilityMeasure (Fin (n + 1) → ℝ)}

theorem sol_continuous_u_space (h : IsMFGClassicalSolution F G m₀ T u m μ) {t : ℝ}
    (ht : t ∈ Icc 0 T) : Continuous fun y => u y t :=
  continuousOn_univ.1 (h.1.comp (continuous_id.prodMk continuous_const).continuousOn
    fun y _ => ⟨mem_univ y, ht⟩)

theorem sol_continuousOn_u_time (h : IsMFGClassicalSolution F G m₀ T u m μ)
    (y : Fin (n + 1) → ℝ) : ContinuousOn (fun s => u y s) (Icc 0 T) :=
  h.1.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hs => ⟨mem_univ y, hs⟩

/-- `u(·, t)` is `(n+1)B`-Lipschitz for every `t ∈ [0, T]` (on `(0, T)` from `|∇u| ≤ B`, then
by continuity up to the ends). -/
theorem sol_abs_u_sub_le (h : IsMFGClassicalSolution F G m₀ T u m μ) (hT : 0 < T) {B : ℝ}
    (hB : 0 ≤ B) (hg : ∀ x, ∀ t ∈ Ioo 0 T, ‖grad (fun y => u y t) x‖ ≤ B) {t : ℝ}
    (ht : t ∈ Icc 0 T) (y y' : Fin (n + 1) → ℝ) :
    |u y t - u y' t| ≤ ((n + 1 : ℕ) : ℝ) * B * ‖y - y'‖ := by
  have hin : ∀ s ∈ Ioo 0 T, |u y s - u y' s| ≤ ((n + 1 : ℕ) : ℝ) * B * ‖y - y'‖ :=
    fun s hs => abs_sub_le_of_norm_grad_le (((h.2.2.1 s hs).1).differentiable (by norm_num)) hB
      (fun x => hg x s hs) y y'
  have hcl : closure (Ioo (0 : ℝ) T) = Icc 0 T := closure_Ioo hT.ne
  refine le_on_closure (f := fun s => |u y s - u y' s|)
    (g := fun _ => ((n + 1 : ℕ) : ℝ) * B * ‖y - y'‖) hin ?_ continuousOn_const (hcl ▸ ht)
  rw [hcl]
  exact ((sol_continuousOn_u_time h y).sub (sol_continuousOn_u_time h y')).abs

theorem colePhi_le {B : ℝ}
    (hu : ∀ x, ∀ t ∈ Icc 0 T, |u x t| ≤ B) {x : Fin (n + 1) → ℝ} {t : ℝ} (ht : t ∈ Icc 0 T) :
    colePhi u x t ≤ exp (B / 2) := by
  unfold colePhi
  refine exp_le_exp.2 ?_
  have := (abs_le.1 (hu x t ht)).1
  linarith

/-- `φ(·, t)` is Lipschitz with constant `e^{B/2} (n+1) B / 2`. -/
theorem colePhi_abs_sub_le (h : IsMFGClassicalSolution F G m₀ T u m μ) (hT : 0 < T) {B : ℝ}
    (hB : 0 ≤ B) (hu : ∀ x, ∀ t ∈ Icc 0 T, |u x t| ≤ B)
    (hg : ∀ x, ∀ t ∈ Ioo 0 T, ‖grad (fun y => u y t) x‖ ≤ B) {t : ℝ}
    (ht : t ∈ Icc 0 T) (y y' : Fin (n + 1) → ℝ) :
    |colePhi u y t - colePhi u y' t| ≤
      exp (B / 2) / 2 * (((n + 1 : ℕ) : ℝ) * B) * ‖y - y'‖ := by
  unfold colePhi
  have h1 := (abs_le.1 (hu y t ht)).1
  have h2 := (abs_le.1 (hu y' t ht)).1
  calc |exp (-u y t / 2) - exp (-u y' t / 2)|
      ≤ exp (B / 2) * |-u y t / 2 - -u y' t / 2| :=
        abs_exp_sub_exp_le (by linarith) (by linarith)
    _ = exp (B / 2) / 2 * |u y t - u y' t| := by
        rw [show -u y t / 2 - -u y' t / 2 = -((u y t - u y' t) / 2) by ring, abs_neg,
          abs_div, abs_two]
        ring
    _ ≤ exp (B / 2) / 2 * (((n + 1 : ℕ) : ℝ) * B * ‖y - y'‖) := by
        gcongr; exact sol_abs_u_sub_le h hT hB hg ht y y'
    _ = _ := by ring

/-- Joint continuity of `(x, t) ↦ F x (μ t)` on `ℝᵈ × [0, T]`, from the Wanted's (moment
conditional) Lipschitz hypothesis and `W₁`-continuity of `t ↦ μ t`. -/
theorem continuousOn_F_sol_of_wanted (h : IsMFGClassicalSolution F G m₀ T u m μ) {C₀ : ℝ}
    (hFL : ∀ x₁ x₂ (μ₁ μ₂ : ProbabilityMeasure (Fin (n + 1) → ℝ)),
      Integrable (fun y => ‖y‖) (μ₁ : Measure (Fin (n + 1) → ℝ)) →
      Integrable (fun y => ‖y‖) (μ₂ : Measure (Fin (n + 1) → ℝ)) →
      |F x₁ μ₁ - F x₂ μ₂| ≤ C₀ * (‖x₁ - x₂‖ + (wasserstein 1 μ₁ μ₂).toReal))
    (hW : ∀ t₀ ∈ Icc 0 T,
      Tendsto (fun t => (wasserstein 1 (μ t) (μ t₀)).toReal) (𝓝[Icc 0 T] t₀) (𝓝 0)) :
    ContinuousOn (fun q : (Fin (n + 1) → ℝ) × ℝ => F q.1 (μ q.2)) (univ ×ˢ Icc 0 T) := by
  have mom : ∀ t ∈ Icc 0 T, Integrable (fun y => ‖y‖) (μ t : Measure (Fin (n + 1) → ℝ)) :=
    fun t ht => (h.2.2.2.2.1 t ht).2.2
  rintro ⟨x₀, t₀⟩ ⟨-, ht₀⟩
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsnd : Tendsto (fun q : (Fin (n + 1) → ℝ) × ℝ => q.2) (𝓝[univ ×ˢ Icc 0 T] (x₀, t₀))
      (𝓝[Icc 0 T] t₀) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun q hq => hq.2⟩
  have hfst : Tendsto (fun q : (Fin (n + 1) → ℝ) × ℝ => ‖q.1 - x₀‖)
      (𝓝[univ ×ˢ Icc 0 T] (x₀, t₀)) (𝓝 0) := by
    have : Tendsto (fun q : (Fin (n + 1) → ℝ) × ℝ => ‖q.1 - x₀‖) (𝓝 (x₀, t₀)) (𝓝 ‖x₀ - x₀‖) :=
      ((continuous_fst.sub continuous_const).norm).tendsto _
    simpa using this.mono_left nhdsWithin_le_nhds
  have hbound := (hfst.add ((hW t₀ ht₀).comp hsnd)).const_mul C₀
  rw [add_zero, mul_zero] at hbound
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [Real.norm_eq_abs]
  exact hFL _ _ _ _ (mom q.2 hq.2) (mom t₀ ht₀)

variable (h : IsMFGClassicalSolution F G m₀ T u m μ) (hT : 0 < T) {C₀ : ℝ}
  (hFb : ∀ x (μ : ProbabilityMeasure (Fin (n + 1) → ℝ)),
    Integrable (fun y => ‖y‖) (μ : Measure (Fin (n + 1) → ℝ)) → |F x μ| ≤ C₀)
  (hFL : ∀ x₁ x₂ (μ₁ μ₂ : ProbabilityMeasure (Fin (n + 1) → ℝ)),
    Integrable (fun y => ‖y‖) (μ₁ : Measure (Fin (n + 1) → ℝ)) →
    Integrable (fun y => ‖y‖) (μ₂ : Measure (Fin (n + 1) → ℝ)) →
    |F x₁ μ₁ - F x₂ μ₂| ≤ C₀ * (‖x₁ - x₂‖ + (wasserstein 1 μ₁ μ₂).toReal))
  (hW : ∀ t₀ ∈ Icc 0 T,
    Tendsto (fun t => (wasserstein 1 (μ t) (μ t₀)).toReal) (𝓝[Icc 0 T] t₀) (𝓝 0))
  {B : ℝ} (hB : 0 ≤ B) (hu : ∀ x, ∀ t ∈ Icc 0 T, |u x t| ≤ B)
  (hg : ∀ x, ∀ t ∈ Ioo 0 T, ‖grad (fun y => u y t) x‖ ≤ B)
  {T' : ℝ} (hT'0 : 0 < T') (hT'T : T' ≤ T)

include hT'0 hT'T

theorem clampT_mem' (s : ℝ) : clampT T' s ∈ Icc 0 T :=
  ⟨(clampT_mem hT'0.le s).1, (clampT_mem hT'0.le s).2.trans hT'T⟩

include h hFL hW in
theorem continuous_srcU :
    Continuous fun q : (Fin (n + 1) → ℝ) × ℝ => srcU F μ u T' q.1 q.2 := by
  have hcl : Continuous fun q : (Fin (n + 1) → ℝ) × ℝ => (q.1, clampT T' q.2) :=
    continuous_fst.prodMk ((continuous_clampT T').comp continuous_snd)
  have hmem : ∀ q : (Fin (n + 1) → ℝ) × ℝ, (q.1, clampT T' q.2) ∈ univ ×ˢ Icc 0 T :=
    fun q => ⟨mem_univ _, clampT_mem' hT'0 hT'T q.2⟩
  have hF := (continuousOn_F_sol_of_wanted h hFL hW).comp_continuous hcl hmem
  have hu' := h.1.comp_continuous hcl hmem
  unfold srcU colePhi
  exact ((hF.div_const 2).neg).mul ((hu'.neg.div_const 2).rexp)

include h hT hFb hFL hW hB hu hg in
/-- **The source of the `φ`-equation is a Duhamel source.** -/
theorem duhamelSource_srcU :
    DuhamelSource (srcU F μ u T') (C₀ / 2 * exp (B / 2))
      (C₀ / 2 * (exp (B / 2) / 2 * (((n + 1 : ℕ) : ℝ) * B)) + exp (B / 2) * (C₀ / 2)) := by
  have hj := continuous_srcU h hFL hW hT'0 hT'T
  have mom : ∀ s, Integrable (fun y => ‖y‖) (μ (clampT T' s) : Measure (Fin (n + 1) → ℝ)) :=
    fun s => (h.2.2.2.2.1 _ (clampT_mem' hT'0 hT'T s)).2.2
  have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans (hFb 0 (μ 0) (h.2.2.2.2.1 0 ⟨le_rfl, hT.le⟩).2.2)
  refine ⟨fun s => hj.comp (continuous_id.prodMk continuous_const), hj.measurable,
    fun y s => ?_, by positivity, fun y y' s => ?_⟩
  · unfold srcU
    rw [abs_mul, abs_neg, abs_div, abs_two, abs_of_pos (colePhi_pos u y _)]
    have h1 := hFb y _ (mom s)
    have h2 := colePhi_le hu (x := y) (clampT_mem' hT'0 hT'T s)
    have h3 := (colePhi_pos u y (clampT T' s)).le
    gcongr
  · unfold srcU
    set c := clampT T' s
    have hc := clampT_mem' hT'0 hT'T s
    have hF1 := hFb y _ (mom s)
    have hFl : |F y (μ c) - F y' (μ c)| ≤ C₀ * ‖y - y'‖ := by
      have := hFL y y' (μ c) (μ c) (mom s) (mom s)
      rwa [wasserstein_self one_pos, ENNReal.toReal_zero, add_zero] at this
    have hφ := colePhi_abs_sub_le h hT hB hu hg hc y y'
    have hφb := colePhi_le hu (x := y') hc
    have hφ0 := (colePhi_pos u y' c).le
    have e : -(F y (μ c) / 2) * colePhi u y c - -(F y' (μ c) / 2) * colePhi u y' c =
        -(F y (μ c) / 2 * (colePhi u y c - colePhi u y' c) +
          colePhi u y' c * ((F y (μ c) - F y' (μ c)) / 2)) := by ring
    rw [e, abs_neg]
    calc _ ≤ |F y (μ c) / 2 * (colePhi u y c - colePhi u y' c)| +
          |colePhi u y' c * ((F y (μ c) - F y' (μ c)) / 2)| := abs_add_le _ _
      _ = |F y (μ c)| / 2 * |colePhi u y c - colePhi u y' c| +
          colePhi u y' c * (|F y (μ c) - F y' (μ c)| / 2) := by
          rw [abs_mul, abs_mul, abs_div, abs_div, abs_two, abs_of_nonneg hφ0]
      _ ≤ C₀ / 2 * (exp (B / 2) / 2 * (((n + 1 : ℕ) : ℝ) * B) * ‖y - y'‖) +
          exp (B / 2) * (C₀ * ‖y - y'‖ / 2) := by
          gcongr
      _ = _ := by ring

include h hT hFb hFL hW hB hu hg in
/-- **`u`-side identification (V6).** For `0 < T' ≤ T`, `φ = e^{-u/2}` equals its Duhamel
representation `P_{T'-t} φ(·, T') + ∫_{(t, T']} P_{s-t} h(·, s) ds` on `ℝᵈ × [0, T']`. -/
theorem colePhi_eq_phiRep : ∀ x, ∀ t ∈ Icc 0 T', colePhi u x t = phiRep F μ u T' x t := by
  have H := duhamelSource_srcU h hT hFb hFL hW hB hu hg hT'0 hT'T
  have hMh : 0 ≤ C₀ / 2 * exp (B / 2) := H.M_nonneg
  have hT'mem : T' ∈ Icc 0 T := ⟨hT'0.le, hT'T⟩
  have hfc : Continuous fun y => colePhi u y T' :=
    ((sol_continuous_u_space h hT'mem).neg.div_const 2).rexp
  have hfM : ∀ y, |colePhi u y T'| ≤ exp (B / 2) := fun y => by
    rw [abs_of_pos (colePhi_pos u y T')]; exact colePhi_le hu hT'mem
  have hfL : ∀ y y', |colePhi u y T' - colePhi u y' T'| ≤
      exp (B / 2) / 2 * (((n + 1 : ℕ) : ℝ) * B) * ‖y - y'‖ :=
    colePhi_abs_sub_le h hT hB hu hg hT'mem
  have hL0 : 0 ≤ exp (B / 2) / 2 * (((n + 1 : ℕ) : ℝ) * B) := by positivity
  have hsc : ∀ y, Continuous fun s => srcU F μ u T' y s :=
    fun y => (continuous_srcU h hFL hW hT'0 hT'T).comp (continuous_const.prodMk continuous_id)
  have hIcc : Icc 0 T' ⊆ Icc 0 T := Icc_subset_Icc_right hT'T
  have hIoo : ∀ {t}, t ∈ Ioo 0 T' → t ∈ Ioo 0 T := fun ht => ⟨ht.1, ht.2.trans_le hT'T⟩
  -- continuity
  have hφc : ContinuousOn (fun q : (Fin (n + 1) → ℝ) × ℝ => colePhi u q.1 q.2)
      (univ ×ˢ Icc 0 T') :=
    ((h.1.mono (prod_mono subset_rfl hIcc)).neg.div_const 2).rexp
  have hrc : Continuous fun q : (Fin (n + 1) → ℝ) × ℝ => phiRep F μ u T' q.1 q.2 :=
    (continuous_terminalTerm hfc hfM hL0 hfL T').add (H.continuous_duhamel hsc T')
  -- bound
  have hMb : ∀ x, ∀ t ∈ Icc 0 T', |colePhi u x t - phiRep F μ u T' x t| ≤
      exp (B / 2) + exp (B / 2) + C₀ / 2 * exp (B / 2) * T' := by
    intro x t ht
    have a1 : |colePhi u x t| ≤ exp (B / 2) := by
      rw [abs_of_pos (colePhi_pos u x t)]; exact colePhi_le hu (hIcc ht)
    have a2 := abs_terminalTerm_le hfc hfM T' t x
    have a3 := H.abs_duhamel_le ht.2 x
    have a4 : C₀ / 2 * exp (B / 2) * (T' - t) ≤ C₀ / 2 * exp (B / 2) * T' :=
      mul_le_mul_of_nonneg_left (by linarith [ht.1]) hMh
    unfold phiRep
    calc _ ≤ |colePhi u x t| + (|terminalTerm (fun y => colePhi u y T') T' x t| +
          |duhamel (srcU F μ u T') T' x t|) :=
          (abs_sub _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ ≤ _ := by linarith
  -- space regularity
  have hφx : ∀ t ∈ Ioo 0 T', ContDiff ℝ 2 (fun x => colePhi u x t) := fun t ht =>
    ((h.2.2.1 t (hIoo ht)).1.neg.div_const 2).exp
  have hPx : ∀ t ∈ Ioo 0 T', ContDiff ℝ 2
      (fun x => terminalTerm (fun y => colePhi u y T') T' x t) := fun t ht =>
    (contDiff_terminalTerm hfc hfM ht.2).of_le (by simp)
  have hDx : ∀ t, ContDiff ℝ 2 (fun x => duhamel (srcU F μ u T') T' x t) := fun t =>
    (H.duhamel_contDiff_two T' t).1
  have hrx : ∀ t ∈ Ioo 0 T', ContDiff ℝ 2 (fun x => phiRep F μ u T' x t) := fun t ht =>
    (hPx t ht).add (hDx t)
  -- time derivatives
  have hφd : ∀ x, ∀ t ∈ Ioo 0 T', HasDerivAt (fun s => colePhi u x s)
      (colePhi u x t * (-deriv (u x) t / 2)) t := fun x t ht =>
    ((sol_hasDerivAt_u h x (hIoo ht)).neg.div_const 2).exp
  have hrd : ∀ x, ∀ t ∈ Ioo 0 T', HasDerivAt (fun s => phiRep F μ u T' x s)
      (-divergence (grad fun y => initTerm (fun y => colePhi u y T') y (T' - t)) x +
        (-srcU F μ u T' x t - divergence (grad fun y => duhamel (srcU F μ u T') T' y t) x)) t :=
    fun x t ht => (hasDerivAt_terminalTerm hfc hfM x ht.2).add
      (H.hasDerivAt_duhamel x (hsc x) ht.2)
  -- the equation
  have heq : ∀ t ∈ Ioo 0 T', ∀ x,
      -deriv (fun s => colePhi u x s - phiRep F μ u T' x s) t -
        divergence (grad fun y => colePhi u y t - phiRep F μ u T' y t) x +
        ∑ i, (fun (_ : Fin (n + 1) → ℝ) (_ : ℝ) (_ : Fin (n + 1)) => (0 : ℝ)) x t i *
          grad (fun y => colePhi u y t - phiRep F μ u T' y t) x i = 0 := by
    intro t ht x
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    rw [((hφd x t ht).fun_sub (hrd x t ht)).deriv, divergence_grad_sub (hφx t ht) (hrx t ht)]
    have hrep : (fun y => phiRep F μ u T' y t) = fun y =>
        initTerm (fun y => colePhi u y T') y (T' - t) + duhamel (srcU F μ u T') T' y t := by
      funext y; simp [phiRep, terminalTerm, ht.2]
    have hPx' : ContDiff ℝ 2 (fun y => initTerm (fun y => colePhi u y T') y (T' - t)) := by
      have := hPx t ht
      simpa [terminalTerm, ht.2] using this
    rw [hrep, divergence_grad_add hPx' (hDx t)]
    have hU : ContDiff ℝ 2 (fun y => -u y t) := (h.2.2.1 t (hIoo ht)).1.neg
    have hφeq : (fun y => colePhi u y t) = mulHalfExp (fun y => -u y t) (fun _ => (1 : ℝ)) := by
      funext y; simp [colePhi, mulHalfExp]
    rw [hφeq, lap_mulHalfExp hU contDiff_const]
    have hgU : ∀ i, grad (fun y => -u y t) x i = -grad (fun y => u y t) x i :=
      fun i => pderiv_neg' _ i x
    have h1 : divergence (grad fun _ : Fin (n + 1) → ℝ => (1 : ℝ)) x = 0 := by
      simp [divergence, grad, pderiv]
    have h2 : ∀ i, pderiv i (fun _ : Fin (n + 1) → ℝ => (1 : ℝ)) x = 0 := fun i => by
      simp [pderiv]
    have hsrc : srcU F μ u T' x t = -(F x (μ t) / 2) * colePhi u x t := by
      simp [srcU, clampT_of_mem (Ioo_subset_Icc_self ht)]
    have hjb := h.2.2.2.2.2.1 t (hIoo ht) x
    simp only [hgU, neg_sq, h1, h2, zero_mul, Finset.sum_const_zero, divergence_grad_neg, hsrc]
    unfold colePhi
    linear_combination (-(exp (-u x t / 2) / 2)) * hjb
  have key := eq_zero_of_backward_eq (w := fun x t => colePhi u x t - phiRep F μ u T' x t)
    (b := fun _ _ _ => 0) (T := T') (B := 0) le_rfl (hφc.sub hrc.continuousOn) hMb
    (fun t ht => (hφx t ht).sub (hrx t ht))
    (fun x t ht => ((hφd x t ht).sub (hrd x t ht)).differentiableAt)
    (fun _ _ _ _ => by simp) heq (fun x => by
      simp [phiRep, terminalTerm, DuhamelSource.duhamel_eq_zero (h := srcU F μ u T') (le_refl T')])
  intro x t ht
  exact sub_eq_zero.1 (key x t ht)

include h hT hFb hFL hW hB hu hg in
/-- **Local bound on `∂ₜu`.** For `b < T'`, `∂ₜu` is bounded on `ℝᵈ × (0, b]`:
`∂ₜu = -2 e^{u/2} ∂ₜφ` and `∂ₜφ = -Δ P_{T'-t} φ(T') - h - Δ ∫ P h` from the Duhamel
representation, each term bounded there (`|D² P_r f| ≤ L_f/√(2r)`, `|h| ≤ M`,
`∫_t^{T'} d L/√(2(s-t)) ds ≤ d L √(2T')`). -/
theorem abs_deriv_sol_u_le {b : ℝ} (hbT' : b < T') :
    ∃ K, ∀ x, ∀ t ∈ Ioc 0 b, |deriv (u x) t| ≤ K := by
  have H := duhamelSource_srcU h hT hFb hFL hW hB hu hg hT'0 hT'T
  have hrep := colePhi_eq_phiRep h hT hFb hFL hW hB hu hg hT'0 hT'T
  have hT'mem : T' ∈ Icc 0 T := ⟨hT'0.le, hT'T⟩
  have hfc : Continuous fun y => colePhi u y T' :=
    ((sol_continuous_u_space h hT'mem).neg.div_const 2).rexp
  have hfM : ∀ y, |colePhi u y T'| ≤ exp (B / 2) := fun y => by
    rw [abs_of_pos (colePhi_pos u y T')]; exact colePhi_le hu hT'mem
  have hfL : ∀ y y', |colePhi u y T' - colePhi u y' T'| ≤
      exp (B / 2) / 2 * (((n + 1 : ℕ) : ℝ) * B) * ‖y - y'‖ :=
    colePhi_abs_sub_le h hT hB hu hg hT'mem
  have hL0 : 0 ≤ exp (B / 2) / 2 * (((n + 1 : ℕ) : ℝ) * B) := by positivity
  have hsc : ∀ y, Continuous fun s => srcU F μ u T' y s :=
    fun y => (continuous_srcU h hFL hW hT'0 hT'T).comp (continuous_const.prodMk continuous_id)
  set Lf := exp (B / 2) / 2 * (((n + 1 : ℕ) : ℝ) * B) with hLf
  set Lh := C₀ / 2 * (exp (B / 2) / 2 * (((n + 1 : ℕ) : ℝ) * B)) + exp (B / 2) * (C₀ / 2)
    with hLh
  set Mh := C₀ / 2 * exp (B / 2) with hMh
  have hLh0 : 0 ≤ Lh := H.lip_nonneg
  have hd0 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨2 * exp (B / 2) * (((n + 1 : ℕ) : ℝ) * (Lf / √(2 * (T' - b))) + Mh +
    ((n + 1 : ℕ) : ℝ) * Lh * √(2 * T')), fun x t ht => ?_⟩
  have ht' : t ∈ Ioo 0 T' := ⟨ht.1, ht.2.trans_lt hbT'⟩
  have htT : t ∈ Ioo 0 T := ⟨ht.1, ht'.2.trans_le hT'T⟩
  have hpos : 0 < T' - t := sub_pos.2 ht'.2
  -- the two derivatives of `φ` at `t`
  have hφd : HasDerivAt (fun s => colePhi u x s) (colePhi u x t * (-deriv (u x) t / 2)) t :=
    ((sol_hasDerivAt_u h x htT).neg.div_const 2).exp
  have hrd : HasDerivAt (fun s => phiRep F μ u T' x s)
      (-divergence (grad fun y => initTerm (fun y => colePhi u y T') y (T' - t)) x +
        (-srcU F μ u T' x t - divergence (grad fun y => duhamel (srcU F μ u T') T' y t) x)) t :=
    (hasDerivAt_terminalTerm hfc hfM x ht'.2).add (H.hasDerivAt_duhamel x (hsc x) ht'.2)
  have hev : (fun s => colePhi u x s) =ᶠ[𝓝 t] fun s => phiRep F μ u T' x s := by
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with s hs
    exact hrep x s (Ioo_subset_Icc_self hs)
  have huniq := hφd.unique (hrd.congr_of_eventuallyEq hev)
  set D := -divergence (grad fun y => initTerm (fun y => colePhi u y T') y (T' - t)) x +
    (-srcU F μ u T' x t - divergence (grad fun y => duhamel (srcU F μ u T') T' y t) x) with hD
  -- `∂ₜu = -2 e^{u/2} D`
  have hu' : deriv (u x) t = -2 * exp (u x t / 2) * D := by
    have he : exp (u x t / 2) * colePhi u x t = 1 := by
      unfold colePhi; rw [← exp_add]; ring_nf; exact exp_zero
    rw [← huniq]
    linear_combination (-(deriv (u x) t)) * he
  have hexp : exp (u x t / 2) ≤ exp (B / 2) :=
    exp_le_exp.2 (by linarith [(abs_le.1 (hu x t (Ioo_subset_Icc_self htT))).2])
  -- the three bounds
  have b1 : |divergence (grad fun y => initTerm (fun y => colePhi u y T') y (T' - t)) x| ≤
      ((n + 1 : ℕ) : ℝ) * (Lf / √(2 * (T' - b))) := by
    unfold divergence grad
    calc _ ≤ ∑ i, |pderiv i (fun y => pderiv i
            (fun y => initTerm (fun y => colePhi u y T') y (T' - t)) y) x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (n + 1), Lf / √(2 * (T' - b)) := Finset.sum_le_sum fun i _ =>
          (abs_pderiv_pderiv_initTerm_le hfc hfM hL0 hfL hpos x i i).trans
            (div_le_div_of_nonneg_left hL0 (by have := sub_pos.2 hbT'; positivity)
              (Real.sqrt_le_sqrt (by linarith [ht.2])))
      _ = _ := by simp
  have b2 : |srcU F μ u T' x t| ≤ Mh := H.bdd x t
  have b3 : |divergence (grad fun y => duhamel (srcU F μ u T') T' y t) x| ≤
      ((n + 1 : ℕ) : ℝ) * Lh * √(2 * T') := by
    rw [H.duhamel_laplacian, ← Real.norm_eq_abs]
    have hint : Integrable (fun s => ((n + 1 : ℕ) : ℝ) * Lh * (1 / √(2 * (s - t))))
        (volume.restrict (Ioc t T')) := (integrableOn_inv_sqrt_sub t T').const_mul _
    refine (norm_integral_le_of_norm_le hint ((ae_restrict_mem measurableSet_Ioc).mono
      fun s hs => ?_)).trans ?_
    · rw [Real.norm_eq_abs]
      have := H.abs_lapP_le x s (sub_pos.2 hs.1)
      unfold lapP at this
      calc _ ≤ _ := this
        _ = _ := by ring
    · rw [integral_const_mul, show T' = t + (T' - t) by ring, integral_inv_sqrt_sub hpos.le,
        show t + (T' - t) = T' by ring]
      gcongr
      linarith [ht.1]
  rw [hu', abs_mul, abs_mul, abs_of_pos (exp_pos _), show |(-2 : ℝ)| = 2 by norm_num]
  have hD' : |D| ≤ ((n + 1 : ℕ) : ℝ) * (Lf / √(2 * (T' - b))) + Mh +
      ((n + 1 : ℕ) : ℝ) * Lh * √(2 * T') := by
    rw [hD]
    calc _ ≤ |divergence (grad fun y => initTerm (fun y => colePhi u y T') y (T' - t)) x| +
          (|srcU F μ u T' x t| +
            |divergence (grad fun y => duhamel (srcU F μ u T') T' y t) x|) := by
          refine (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]) ?_)
          exact (abs_sub _ _).trans (by rw [abs_neg])
      _ ≤ _ := by linarith
  have hD0 : 0 ≤ ((n + 1 : ℕ) : ℝ) * (Lf / √(2 * (T' - b))) + Mh +
      ((n + 1 : ℕ) : ℝ) * Lh * √(2 * T') := (abs_nonneg _).trans hD'
  calc 2 * exp (u x t / 2) * |D| ≤ 2 * exp (B / 2) * |D| := by gcongr
    _ ≤ _ := by gcongr

end Sol

section Wanted

variable {n : ℕ} {F G : (Fin (n + 1) → ℝ) → ProbabilityMeasure (Fin (n + 1) → ℝ) → ℝ}
  {m₀ : (Fin (n + 1) → ℝ) → ℝ} {T : ℝ} {u m : (Fin (n + 1) → ℝ) → ℝ → ℝ}
  {μ : ℝ → ProbabilityMeasure (Fin (n + 1) → ℝ)}

/-- **V6 (`u`-side) from the Wanted's hypotheses verbatim.** The named regularity Prop
`TimeDerivLocallyIntegrable T u` holds for every classical solution in dimension `n + 1`. -/
theorem timeDerivLocallyIntegrable_u_of_wanted (h : IsMFGClassicalSolution F G m₀ T u m μ)
    (hT : 0 < T) (C₀ : ℝ)
    (hFb : ∀ x (μ : ProbabilityMeasure (Fin (n + 1) → ℝ)),
      Integrable (fun y => ‖y‖) (μ : Measure (Fin (n + 1) → ℝ)) → |F x μ| ≤ C₀)
    (hFL : ∀ x₁ x₂ (μ₁ μ₂ : ProbabilityMeasure (Fin (n + 1) → ℝ)),
      Integrable (fun y => ‖y‖) (μ₁ : Measure (Fin (n + 1) → ℝ)) →
      Integrable (fun y => ‖y‖) (μ₂ : Measure (Fin (n + 1) → ℝ)) →
      |F x₁ μ₁ - F x₂ μ₂| ≤ C₀ * (‖x₁ - x₂‖ + (wasserstein 1 μ₁ μ₂).toReal))
    (hm₀ : (∀ x, 0 ≤ m₀ x) ∧ ∫ x, m₀ x = 1 ∧
      (∃ α ∈ Ioc (0 : ℝ) 1, ∃ C, ∀ x y, |m₀ x - m₀ y| ≤ C * ‖x - y‖ ^ α) ∧
      Integrable (fun x => ‖x‖ ^ 2 * m₀ x))
    (hbd : ∃ B, ∀ x, (∀ t ∈ Icc 0 T, |u x t| ≤ B) ∧
      ∀ t ∈ Ioo 0 T, ‖grad (fun y => u y t) x‖ ≤ B) :
    TimeDerivLocallyIntegrable T u := by
  have hW : ∀ t₀ ∈ Icc 0 T,
      Tendsto (fun t => (wasserstein 1 (μ t) (μ t₀)).toReal) (𝓝[Icc 0 T] t₀) (𝓝 0) :=
    fun t₀ ht₀ => (tendsto_wasserstein_sol_of_wanted h hT C₀ hFb hm₀ hbd ht₀).2
  obtain ⟨B, hB⟩ := hbd
  have hB0 : 0 ≤ B := (abs_nonneg _).trans ((hB 0).1 0 ⟨le_rfl, hT.le⟩)
  intro a b r ha hb
  rcases lt_or_ge b a with hba | hab
  · rw [Icc_eq_empty hba.not_ge, prod_empty]
    exact integrableOn_empty
  have hT'0 : 0 < (b + T) / 2 := by linarith
  have hT'T : (b + T) / 2 ≤ T := by linarith
  have hbT' : b < (b + T) / 2 := by linarith
  obtain ⟨K, hK⟩ := abs_deriv_sol_u_le h hT hFb hFL hW hB0 (fun x => (hB x).1)
    (fun x => (hB x).2) hT'0 hT'T hbT'
  have hcont : Continuous (Function.uncurry fun (x : Fin (n + 1) → ℝ) (s : ℝ) =>
      u x (clampT T s)) :=
    h.1.comp_continuous (continuous_fst.prodMk ((continuous_clampT T).comp continuous_snd))
      fun q => ⟨mem_univ _, clampT_mem hT.le _⟩
  have hmeas := measurable_deriv_with_param hcont
  have hS : MeasurableSet (closedBall (0 : Fin (n + 1) → ℝ) r ×ˢ Icc a b) :=
    measurableSet_closedBall.prod measurableSet_Icc
  have heq : ∀ q ∈ closedBall (0 : Fin (n + 1) → ℝ) r ×ˢ Icc a b,
      deriv (fun s => u q.1 (clampT T s)) q.2 = deriv (u q.1) q.2 := by
    rintro q ⟨-, hq⟩
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds (ha.trans_le hq.1) (hq.2.trans_lt hb)] with s hs
    rw [clampT_of_mem (Ioo_subset_Icc_self hs)]
  have hI : IntegrableOn (fun q : (Fin (n + 1) → ℝ) × ℝ =>
      deriv (fun s => u q.1 (clampT T s)) q.2) (closedBall 0 r ×ˢ Icc a b) := by
    refine Measure.integrableOn_of_bounded (M := K)
      ((isCompact_closedBall 0 r).prod isCompact_Icc).measure_lt_top.ne
      hmeas.aestronglyMeasurable ((ae_restrict_mem hS).mono fun q hq => ?_)
    rw [heq q hq, Real.norm_eq_abs]
    exact hK q.1 q.2 ⟨ha.trans_le hq.2.1, hq.2.2⟩
  exact hI.congr_fun heq hS

end Wanted

end MathlibExt.GameTheory.MFGUniqueness
