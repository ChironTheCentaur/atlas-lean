/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.GameTheory.MFGUniqueness.RoughSource

/-!
# Local bound on `∂ₜm` (rung V6, `m`-side)

The Cole–Hopf density `ψ = m e^{u/2}` solves `∂ₜψ = Δψ - (F(·, μ t)/2) ψ`. Reversed in time,
`w(x, τ) = ψ(x, c - τ)` solves the backward equation `-∂_τ w - Δw = h` with
`h = -(F/2) ψ` (`srcM`, time clamped to the window), bounded and jointly continuous.

* Pass 1 (`RoughSource.abs_sub_le_of_backward_bdd`, window `[0, T]`): `ψ(·, t)` is Lipschitz,
  uniformly for `t ≥ a' > 0` (`colePsi_abs_sub_le`).
* Pass 2 (`RoughSource.abs_deriv_le_of_backward`, window `[a', t₂]`): the source is now Lipschitz,
  so `∂ₜψ` is bounded on `ℝᵈ × [a, b]` (`abs_deriv_colePsi_le`).
* `∂ₜm = e^{-u/2} (∂ₜψ - ψ ∂ₜu / 2)` with the `u`-side bound (`abs_deriv_sol_u_le`), so `∂ₜm` is
  locally bounded and `timeDerivLocallyIntegrable_m_of_wanted` holds (dimension `n + 1`).
-/

@[expose] public section

open Real Set Filter Topology Metric MeasureTheory
open scoped ContDiff
open MathlibExt.Probability.FokkerPlanck MathlibExt.GameTheory.MeanFieldGameSystem
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace MathlibExt.GameTheory.MFGUniqueness

variable {d : ℕ}

/-- `ψ` reversed in time from `c`. -/
noncomputable def revPsi (u m : (Fin d → ℝ) → ℝ → ℝ) (c : ℝ) (x : Fin d → ℝ) (τ : ℝ) : ℝ :=
  colePsi u m x (c - τ)

/-- The source of the reversed `ψ`-equation, time clamped to the window `[c - ℓ, c]`. -/
noncomputable def srcM (F : (Fin d → ℝ) → ProbabilityMeasure (Fin d → ℝ) → ℝ)
    (μ : ℝ → ProbabilityMeasure (Fin d → ℝ)) (u m : (Fin d → ℝ) → ℝ → ℝ) (c ℓ : ℝ)
    (x : Fin d → ℝ) (τ : ℝ) : ℝ :=
  -(F x (μ (c - clampT ℓ τ)) / 2) * colePsi u m x (c - clampT ℓ τ)

section Psi

variable {F G : (Fin d → ℝ) → ProbabilityMeasure (Fin d → ℝ) → ℝ}
  {m₀ : (Fin d → ℝ) → ℝ} {T : ℝ} {u m : (Fin d → ℝ) → ℝ → ℝ}
  {μ : ℝ → ProbabilityMeasure (Fin d → ℝ)}

theorem continuousOn_colePsi (h : IsMFGClassicalSolution F G m₀ T u m μ) :
    ContinuousOn (fun q : (Fin d → ℝ) × ℝ => colePsi u m q.1 q.2) (univ ×ˢ Icc 0 T) :=
  h.2.1.mul ((h.1.div_const 2).rexp)

/-- The interior bound on `m` extends to `[0, T]` by continuity. -/
theorem sol_m_le_Icc (h : IsMFGClassicalSolution F G m₀ T u m μ) (hT : 0 < T) {Mm : ℝ}
    (hm : ∀ x, ∀ t ∈ Ioo 0 T, m x t ≤ Mm) : ∀ x, ∀ t ∈ Icc 0 T, m x t ≤ Mm := by
  intro x t ht
  have hcl : closure (Ioo (0 : ℝ) T) = Icc 0 T := closure_Ioo hT.ne
  have hmc : ContinuousOn (fun s => m x s) (Icc 0 T) :=
    h.2.1.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hs => ⟨mem_univ x, hs⟩
  refine le_on_closure (f := fun s => m x s) (g := fun _ => Mm) (fun s hs => hm x s hs)
    (by rw [hcl]; exact hmc) continuousOn_const (hcl ▸ ht)

theorem abs_colePsi_le (h : IsMFGClassicalSolution F G m₀ T u m μ) {B : ℝ}
    (hu : ∀ x, ∀ t ∈ Icc 0 T, |u x t| ≤ B) {Mm : ℝ} (hm : ∀ x, ∀ t ∈ Icc 0 T, m x t ≤ Mm)
    {x : Fin d → ℝ} {t : ℝ} (ht : t ∈ Icc 0 T) : |colePsi u m x t| ≤ Mm * exp (B / 2) := by
  have h0 := (h.2.2.2.2.1 t ht).1 x
  unfold colePsi
  rw [abs_of_nonneg (mul_nonneg h0 (exp_pos _).le)]
  exact mul_le_mul (hm x t ht) (exp_le_exp.2 (by linarith [(abs_le.1 (hu x t ht)).2]))
    (exp_pos _).le (h0.trans (hm x t ht))

theorem contDiff_colePsi_space (h : IsMFGClassicalSolution F G m₀ T u m μ) {t : ℝ}
    (ht : t ∈ Ioo 0 T) : ContDiff ℝ 2 (fun y => colePsi u m y t) :=
  contDiff_mulHalfExp (h.2.2.1 t ht).1 (h.2.2.1 t ht).2

theorem hasDerivAt_colePsi (h : IsMFGClassicalSolution F G m₀ T u m μ) (x : Fin d → ℝ) {t : ℝ}
    (ht : t ∈ Ioo 0 T) : HasDerivAt (colePsi u m x) (deriv (colePsi u m x) t) t := by
  have : HasDerivAt (fun s => m x s * exp (u x s / 2))
      (deriv (m x) t * exp (u x t / 2) + m x t * (exp (u x t / 2) * (deriv (u x) t / 2))) t :=
    (sol_hasDerivAt_m h x ht).mul ((sol_hasDerivAt_u h x ht).div_const 2).exp
  exact this.differentiableAt.hasDerivAt

/-- **The Cole–Hopf density equation** `∂ₜψ = Δψ - (F/2) ψ` on `ℝᵈ × (0, T)`. -/
theorem deriv_colePsi_eq (h : IsMFGClassicalSolution F G m₀ T u m μ) (x : Fin d → ℝ) {t : ℝ}
    (ht : t ∈ Ioo 0 T) :
    deriv (colePsi u m x) t =
      divergence (grad fun y => colePsi u m y t) x - F x (μ t) / 2 * colePsi u m x t := by
  have e1 := deriv_coleZ_eq h 0 x ht
  have hts : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hev : coleZ 0 T u m x =ᶠ[𝓝 t] colePsi u m x := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    rw [coleZ_of_mem (Ioo_subset_Icc_self hs)]; simp
  have hf : (fun y => coleZ 0 T u m y t) = fun y => colePsi u m y t := by
    funext y; rw [coleZ_of_mem hts]; simp
  rw [hev.deriv_eq, hf, coleZ_of_mem hts] at e1
  simpa using e1

/-! #### The reversed equation on a window `[c - ℓ, c] ⊆ [0, T]` -/

variable (h : IsMFGClassicalSolution F G m₀ T u m μ) {c ℓ : ℝ} (hcℓ : 0 ≤ c - ℓ) (hcT : c ≤ T)
include h hcℓ hcT

omit h in
theorem sub_mem_Icc_of_window {τ : ℝ} (hτ : τ ∈ Icc 0 ℓ) : c - τ ∈ Icc 0 T :=
  ⟨by linarith [hτ.2], by linarith [hτ.1]⟩

omit h in
theorem sub_mem_Ioo_of_window {τ : ℝ} (hτ : τ ∈ Ioo 0 ℓ) : c - τ ∈ Ioo 0 T :=
  ⟨by linarith [hτ.2], by linarith [hτ.1]⟩

omit h hcℓ hcT in
theorem sub_clampT_mem (hℓ : 0 ≤ ℓ) (τ : ℝ) : c - clampT ℓ τ ∈ Icc (c - ℓ) c :=
  ⟨by linarith [(clampT_mem hℓ τ).2], by linarith [(clampT_mem hℓ τ).1]⟩

theorem continuousOn_revPsi :
    ContinuousOn (fun q : (Fin d → ℝ) × ℝ => revPsi u m c q.1 q.2) (univ ×ˢ Icc 0 ℓ) :=
  (continuousOn_colePsi h).comp (continuous_fst.prodMk
    (continuous_const.sub continuous_snd)).continuousOn
    fun _ hq => ⟨mem_univ _, sub_mem_Icc_of_window hcℓ hcT hq.2⟩

theorem revPsi_contDiff {τ : ℝ} (hτ : τ ∈ Ioo 0 ℓ) : ContDiff ℝ 2 (fun x => revPsi u m c x τ) :=
  contDiff_colePsi_space h (sub_mem_Ioo_of_window hcℓ hcT hτ)

theorem hasDerivAt_revPsi (x : Fin d → ℝ) {τ : ℝ} (hτ : τ ∈ Ioo 0 ℓ) :
    HasDerivAt (revPsi u m c x) (-deriv (colePsi u m x) (c - τ)) τ := by
  have := (hasDerivAt_colePsi h x (sub_mem_Ioo_of_window hcℓ hcT hτ)).comp τ
    ((hasDerivAt_id τ).const_sub c)
  rw [show revPsi u m c x = (colePsi u m x ∘ fun τ => c - τ) from rfl]
  simpa using this

/-- The reversed `ψ`-equation: `-∂_τ w - Δw = srcM`. -/
theorem revPsi_eq (x : Fin d → ℝ) {τ : ℝ} (hτ : τ ∈ Ioo 0 ℓ) :
    -deriv (revPsi u m c x) τ - divergence (grad fun y => revPsi u m c y τ) x =
      srcM F μ u m c ℓ x τ := by
  rw [(hasDerivAt_revPsi h hcℓ hcT x hτ).deriv,
    deriv_colePsi_eq h x (sub_mem_Ioo_of_window hcℓ hcT hτ)]
  simp only [srcM, revPsi, clampT_of_mem (Ioo_subset_Icc_self hτ)]
  ring

end Psi

section Wanted

variable {n : ℕ} {F G : (Fin (n + 1) → ℝ) → ProbabilityMeasure (Fin (n + 1) → ℝ) → ℝ}
  {m₀ : (Fin (n + 1) → ℝ) → ℝ} {T : ℝ} {u m : (Fin (n + 1) → ℝ) → ℝ → ℝ}
  {μ : ℝ → ProbabilityMeasure (Fin (n + 1) → ℝ)}
  (h : IsMFGClassicalSolution F G m₀ T u m μ) (hT : 0 < T) {C₀ : ℝ}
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
  {Mm : ℝ} (hm : ∀ x, ∀ t ∈ Icc 0 T, m x t ≤ Mm)

/-! #### The source on a window -/

section Window

variable {c ℓ : ℝ} (hcℓ : 0 ≤ c - ℓ) (hcT : c ≤ T) (hℓ : 0 ≤ ℓ)

include h hFL hW hcℓ hcT hℓ in
theorem continuous_srcM : Continuous fun q : (Fin (n + 1) → ℝ) × ℝ => srcM F μ u m c ℓ q.1 q.2 := by
  have hcl : Continuous fun q : (Fin (n + 1) → ℝ) × ℝ => (q.1, c - clampT ℓ q.2) :=
    continuous_fst.prodMk (continuous_const.sub ((continuous_clampT ℓ).comp continuous_snd))
  have hmem : ∀ q : (Fin (n + 1) → ℝ) × ℝ, (q.1, c - clampT ℓ q.2) ∈ univ ×ˢ Icc 0 T :=
    fun q => ⟨mem_univ _, Icc_subset_Icc hcℓ hcT (sub_clampT_mem hℓ q.2)⟩
  have hF := (continuousOn_F_sol_of_wanted h hFL hW).comp_continuous hcl hmem
  have hP := (continuousOn_colePsi h).comp_continuous hcl hmem
  unfold srcM
  exact (hF.div_const 2).neg.mul hP

include h hFb hu hm hcℓ hcT hℓ in
theorem abs_srcM_le (x : Fin (n + 1) → ℝ) (τ : ℝ) :
    |srcM F μ u m c ℓ x τ| ≤ C₀ / 2 * (Mm * exp (B / 2)) := by
  have hmem : c - clampT ℓ τ ∈ Icc 0 T := Icc_subset_Icc hcℓ hcT (sub_clampT_mem hℓ τ)
  unfold srcM
  rw [abs_mul, abs_neg, abs_div, abs_two]
  have h1 := hFb x _ (h.2.2.2.2.1 _ hmem).2.2
  have h2 := abs_colePsi_le h hu hm (x := x) hmem
  have h3 := abs_nonneg (colePsi u m x (c - clampT ℓ τ))
  have hC : 0 ≤ C₀ := (abs_nonneg _).trans h1
  gcongr

include h hT hFb hFL hW hu hm hcℓ hcT hℓ in
/-- With `ψ(·, t)` `L_ψ`-Lipschitz on the window, the source is a `DuhamelSource`. -/
theorem duhamelSource_srcM {Lψ : ℝ} (hLψ0 : 0 ≤ Lψ)
    (hψL : ∀ t ∈ Icc (c - ℓ) c, ∀ y y', |colePsi u m y t - colePsi u m y' t| ≤ Lψ * ‖y - y'‖) :
    DuhamelSource (srcM F μ u m c ℓ) (C₀ / 2 * (Mm * exp (B / 2)))
      (C₀ / 2 * Lψ + Mm * exp (B / 2) * (C₀ / 2)) := by
  have hj := continuous_srcM h hFL hW hcℓ hcT hℓ
  have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans (hFb 0 (μ 0) (h.2.2.2.2.1 0 ⟨le_rfl, hT.le⟩).2.2)
  have hMm : 0 ≤ Mm := ((h.2.2.2.2.1 0 ⟨le_rfl, hT.le⟩).1 0).trans (hm 0 0 ⟨le_rfl, hT.le⟩)
  refine ⟨fun s => hj.comp (continuous_id.prodMk continuous_const), hj.measurable,
    fun y s => abs_srcM_le h hFb hu hm hcℓ hcT hℓ y s, by positivity, fun y y' s => ?_⟩
  set t := c - clampT ℓ s
  have htw : t ∈ Icc (c - ℓ) c := sub_clampT_mem hℓ s
  have hmem : t ∈ Icc 0 T := Icc_subset_Icc hcℓ hcT htw
  have mom := (h.2.2.2.2.1 _ hmem).2.2
  have hF1 := hFb y _ mom
  have hFl : |F y (μ t) - F y' (μ t)| ≤ C₀ * ‖y - y'‖ := by
    have := hFL y y' (μ t) (μ t) mom mom
    rwa [wasserstein_self one_pos, ENNReal.toReal_zero, add_zero] at this
  have hψ := hψL t htw y y'
  have hψb := abs_colePsi_le h hu hm (x := y') hmem
  unfold srcM
  have e : -(F y (μ t) / 2) * colePsi u m y t - -(F y' (μ t) / 2) * colePsi u m y' t =
      -(F y (μ t) / 2 * (colePsi u m y t - colePsi u m y' t) +
        colePsi u m y' t * ((F y (μ t) - F y' (μ t)) / 2)) := by ring
  rw [e, abs_neg]
  calc _ ≤ |F y (μ t) / 2 * (colePsi u m y t - colePsi u m y' t)| +
        |colePsi u m y' t * ((F y (μ t) - F y' (μ t)) / 2)| := abs_add_le _ _
    _ = |F y (μ t)| / 2 * |colePsi u m y t - colePsi u m y' t| +
        |colePsi u m y' t| * (|F y (μ t) - F y' (μ t)| / 2) := by
        rw [abs_mul, abs_mul, abs_div, abs_div, abs_two]
    _ ≤ C₀ / 2 * (Lψ * ‖y - y'‖) + Mm * exp (B / 2) * (C₀ * ‖y - y'‖ / 2) := by
        gcongr
    _ = _ := by ring

end Window

include h hT hFb hFL hW hu hm in
/-- **Pass 1 for `ψ`**: `ψ(·, t)` is Lipschitz for every `t ∈ (0, T]`. -/
theorem colePsi_abs_sub_le : ∀ t ∈ Ioc 0 T, ∀ y y',
    |colePsi u m y t - colePsi u m y' t| ≤ ((n + 1 : ℕ) : ℝ) *
      (Mm * exp (B / 2) / √(2 * t) + C₀ / 2 * (Mm * exp (B / 2)) * √(2 * t)) * ‖y - y'‖ := by
  intro t ht y y'
  have hcℓ : (0 : ℝ) ≤ T - T := by simp
  have key := abs_sub_le_of_backward_bdd (w := revPsi u m T) (h := srcM F μ u m T T)
    (T' := T) (Mw := Mm * exp (B / 2)) (Mh := C₀ / 2 * (Mm * exp (B / 2)))
    (continuousOn_revPsi h hcℓ le_rfl)
    (fun x τ hτ => abs_colePsi_le h hu hm (sub_mem_Icc_of_window hcℓ le_rfl hτ))
    (fun τ hτ => revPsi_contDiff h hcℓ le_rfl hτ)
    (fun x τ hτ => (hasDerivAt_revPsi h hcℓ le_rfl x hτ).differentiableAt)
    (continuous_srcM h hFL hW hcℓ le_rfl hT.le) (abs_srcM_le h hFb hu hm hcℓ le_rfl hT.le)
    (fun τ hτ x => revPsi_eq h hcℓ le_rfl x hτ) (t := T - t)
    ⟨by linarith [ht.2], by linarith [ht.1]⟩ y y'
  simpa [revPsi] using key

include h hT hFb hFL hW hu hm in
/-- **Pass 2 for `ψ`**: `∂ₜψ` is bounded on `ℝᵈ × [a, b]` for `0 < a ≤ b < T`. -/
theorem abs_deriv_colePsi_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbT : b < T) :
    ∃ K, ∀ x, ∀ t ∈ Icc a b, |deriv (colePsi u m x) t| ≤ K := by
  have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans (hFb 0 (μ 0) (h.2.2.2.2.1 0 ⟨le_rfl, hT.le⟩).2.2)
  have hMm : 0 ≤ Mm := ((h.2.2.2.2.1 0 ⟨le_rfl, hT.le⟩).1 0).trans (hm 0 0 ⟨le_rfl, hT.le⟩)
  set Mψ := Mm * exp (B / 2) with hMψ
  have hMψ0 : 0 ≤ Mψ := by positivity
  set a' := a / 2 with ha'
  set c := (b + T) / 2 with hc
  set ℓ := c - a' with hℓ
  have hcℓ : 0 ≤ c - ℓ := by rw [hℓ, ha']; linarith
  have hcT : c ≤ T := by rw [hc]; linarith
  have hℓ0 : 0 < ℓ := by rw [hℓ, hc, ha']; linarith
  set Lψ : ℝ := ((n + 1 : ℕ) : ℝ) * (Mψ / √(2 * a') + C₀ / 2 * Mψ * √(2 * T)) with hLψ
  have hLψ0 : 0 ≤ Lψ := by positivity
  have hψL : ∀ t ∈ Icc (c - ℓ) c, ∀ y y', |colePsi u m y t - colePsi u m y' t| ≤
      Lψ * ‖y - y'‖ := by
    intro t ht y y'
    have hta : a' ≤ t := by have := ht.1; rw [hℓ] at this; linarith
    have ht0 : 0 < t := by rw [ha'] at hta; linarith
    refine (colePsi_abs_sub_le h hT hFb hFL hW hu hm t ⟨ht0, ht.2.trans hcT⟩ y y').trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_)
      (Nat.cast_nonneg _)) (norm_nonneg _)
    · exact div_le_div_of_nonneg_left hMψ0 (by positivity)
        (Real.sqrt_le_sqrt (by linarith))
    · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [ht.2])) (by positivity)
  have H := duhamelSource_srcM h hT hFb hFL hW hu hm hcℓ hcT hℓ0.le hLψ0 hψL
  have hsc : ∀ y, Continuous fun s => srcM F μ u m c ℓ y s := fun y =>
    (continuous_srcM h hFL hW hcℓ hcT hℓ0.le).comp (continuous_const.prodMk continuous_id)
  have hgL : ∀ y y', |revPsi u m c y ℓ - revPsi u m c y' ℓ| ≤ Lψ * ‖y - y'‖ := fun y y' =>
    hψL (c - ℓ) ⟨le_rfl, by linarith⟩ y y'
  have hb₂ : c - a < ℓ := by rw [hℓ, ha']; linarith
  have key := abs_deriv_le_of_backward hℓ0 H hsc (continuousOn_revPsi h hcℓ hcT)
    (fun x τ hτ => abs_colePsi_le h hu hm (sub_mem_Icc_of_window hcℓ hcT hτ))
    (fun τ hτ => revPsi_contDiff h hcℓ hcT hτ)
    (fun x τ hτ => (hasDerivAt_revPsi h hcℓ hcT x hτ).differentiableAt)
    (fun τ hτ x => revPsi_eq h hcℓ hcT x hτ) hLψ0 hgL hb₂
  refine ⟨((n + 1 : ℕ) : ℝ) * (Lψ / √(2 * (ℓ - (c - a)))) + C₀ / 2 * Mψ +
    ((n + 1 : ℕ) : ℝ) * (C₀ / 2 * Lψ + Mψ * (C₀ / 2)) * √(2 * ℓ), fun x t ht => ?_⟩
  have hτ : c - t ∈ Ioc 0 (c - a) := ⟨by rw [hc]; linarith [ht.2], by linarith [ht.1]⟩
  have hτ' : c - t ∈ Ioo 0 ℓ := ⟨hτ.1, hτ.2.trans_lt hb₂⟩
  have := key x (c - t) hτ
  rw [(hasDerivAt_revPsi h hcℓ hcT x hτ').deriv, abs_neg, sub_sub_cancel] at this
  exact this

include h hT hFb hFL hW hB hu hg hm in
/-- **Local bound on `∂ₜm`** on `ℝᵈ × [a, b]`, `0 < a ≤ b < T`. -/
theorem abs_deriv_sol_m_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbT : b < T) :
    ∃ K, ∀ x, ∀ t ∈ Icc a b, |deriv (m x) t| ≤ K := by
  obtain ⟨Kψ, hKψ⟩ := abs_deriv_colePsi_le h hT hFb hFL hW hu hm ha hab hbT
  have hT'0 : 0 < (b + T) / 2 := by linarith
  obtain ⟨Ku, hKu⟩ := abs_deriv_sol_u_le h hT hFb hFL hW hB hu hg hT'0 (by linarith)
    (show b < (b + T) / 2 by linarith)
  have hMm : 0 ≤ Mm := ((h.2.2.2.2.1 0 ⟨le_rfl, hT.le⟩).1 0).trans (hm 0 0 ⟨le_rfl, hT.le⟩)
  refine ⟨Kψ * exp (B / 2) + Mm * exp (B / 2) * (exp (B / 2) * (Ku / 2)), fun x t ht => ?_⟩
  have htT : t ∈ Ioo 0 T := ⟨ha.trans_le ht.1, ht.2.trans_lt hbT⟩
  have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self htT
  have hfun : m x = fun s => colePsi u m x s * exp (-u x s / 2) := by
    funext s
    unfold colePsi
    rw [mul_assoc, ← exp_add, show u x s / 2 + -u x s / 2 = 0 by ring, exp_zero, mul_one]
  have hd : HasDerivAt (fun s => colePsi u m x s * exp (-u x s / 2))
      (deriv (colePsi u m x) t * exp (-u x t / 2) +
        colePsi u m x t * (exp (-u x t / 2) * (-deriv (u x) t / 2))) t :=
    (hasDerivAt_colePsi h x htT).mul ((sol_hasDerivAt_u h x htT).neg.div_const 2).exp
  rw [hfun, hd.deriv]
  have he : exp (-u x t / 2) ≤ exp (B / 2) :=
    exp_le_exp.2 (by linarith [(abs_le.1 (hu x t htI)).1])
  have hψ := abs_colePsi_le h hu hm (x := x) htI
  have hKut := hKu x t ⟨htT.1, ht.2⟩
  calc _ ≤ |deriv (colePsi u m x) t * exp (-u x t / 2)| +
        |colePsi u m x t * (exp (-u x t / 2) * (-deriv (u x) t / 2))| := abs_add_le _ _
    _ = |deriv (colePsi u m x) t| * exp (-u x t / 2) +
        |colePsi u m x t| * (exp (-u x t / 2) * (|deriv (u x) t| / 2)) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_div, abs_neg, abs_two]
    _ ≤ Kψ * exp (B / 2) + Mm * exp (B / 2) * (exp (B / 2) * (Ku / 2)) := by
        have := hKψ x t ht
        gcongr
        · exact (abs_nonneg _).trans this

end Wanted

section WantedThm

variable {n : ℕ} {F G : (Fin (n + 1) → ℝ) → ProbabilityMeasure (Fin (n + 1) → ℝ) → ℝ}
  {m₀ : (Fin (n + 1) → ℝ) → ℝ} {T : ℝ} {u m : (Fin (n + 1) → ℝ) → ℝ → ℝ}
  {μ : ℝ → ProbabilityMeasure (Fin (n + 1) → ℝ)}

/-- **V6 (`m`-side) from the Wanted's hypotheses verbatim.** The named regularity Prop
`TimeDerivLocallyIntegrable T m` holds for every classical solution in dimension `n + 1`. -/
theorem timeDerivLocallyIntegrable_m_of_wanted (h : IsMFGClassicalSolution F G m₀ T u m μ)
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
    TimeDerivLocallyIntegrable T m := by
  have hW : ∀ t₀ ∈ Icc 0 T,
      Tendsto (fun t => (wasserstein 1 (μ t) (μ t₀)).toReal) (𝓝[Icc 0 T] t₀) (𝓝 0) :=
    fun t₀ ht₀ => (tendsto_wasserstein_sol_of_wanted h hT C₀ hFb hm₀ hbd ht₀).2
  obtain ⟨⟨Mm, hMm⟩, -, -⟩ := stepA_of_wanted h hT C₀ hFb hm₀ hbd
  have hm := sol_m_le_Icc h hT hMm
  obtain ⟨B, hB⟩ := hbd
  have hB0 : 0 ≤ B := (abs_nonneg _).trans ((hB 0).1 0 ⟨le_rfl, hT.le⟩)
  intro a b r ha hb
  rcases lt_or_ge b a with hba | hab
  · rw [Icc_eq_empty hba.not_ge, prod_empty]
    exact integrableOn_empty
  obtain ⟨K, hK⟩ := abs_deriv_sol_m_le h hT hFb hFL hW hB0 (fun x => (hB x).1)
    (fun x => (hB x).2) hm ha hab hb
  have hcont : Continuous (Function.uncurry fun (x : Fin (n + 1) → ℝ) (s : ℝ) =>
      m x (clampT T s)) :=
    h.2.1.comp_continuous (continuous_fst.prodMk ((continuous_clampT T).comp continuous_snd))
      fun q => ⟨mem_univ _, clampT_mem hT.le _⟩
  have hmeas := measurable_deriv_with_param hcont
  have hS : MeasurableSet (closedBall (0 : Fin (n + 1) → ℝ) r ×ˢ Icc a b) :=
    measurableSet_closedBall.prod measurableSet_Icc
  have heq : ∀ q ∈ closedBall (0 : Fin (n + 1) → ℝ) r ×ˢ Icc a b,
      deriv (fun s => m q.1 (clampT T s)) q.2 = deriv (m q.1) q.2 := by
    rintro q ⟨-, hq⟩
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds (ha.trans_le hq.1) (hq.2.trans_lt hb)] with s hs
    rw [clampT_of_mem (Ioo_subset_Icc_self hs)]
  have hI : IntegrableOn (fun q : (Fin (n + 1) → ℝ) × ℝ =>
      deriv (fun s => m q.1 (clampT T s)) q.2) (closedBall 0 r ×ˢ Icc a b) := by
    refine Measure.integrableOn_of_bounded (M := K)
      ((isCompact_closedBall 0 r).prod isCompact_Icc).measure_lt_top.ne
      hmeas.aestronglyMeasurable ((ae_restrict_mem hS).mono fun q hq => ?_)
    rw [heq q hq, Real.norm_eq_abs]
    exact hK q.1 q.2 hq.2
  exact hI.congr_fun heq hS

end WantedThm

end MathlibExt.GameTheory.MFGUniqueness
