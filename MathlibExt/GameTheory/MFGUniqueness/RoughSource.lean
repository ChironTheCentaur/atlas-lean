/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.GameTheory.MFGUniqueness.ValueRep

/-!
# Backward heat equation with a merely bounded source (rung V6, `m`-side, pass 1)

The density side of V6 needs the Cole–Hopf density `ψ = m e^{u/2}` to be Lipschitz in space, but
no hypothesis bounds `∇m`. This file proves the generic fact that does it: a bounded continuous
solution `w` of `-∂ₜw - Δw = h` on `ℝᵈ × (0, T')` with `h` only bounded and jointly continuous is
Lipschitz in `x` at every `t < T'`, with constant `d (M_w / √(2(T'-t)) + M_h √(2(T'-t)))`.

Route (no limit in the mollification parameter is ever taken):
* mollify the source and the terminal datum, `h_ε = P_ε h`, `g_ε = P_ε w(·, T')`; these are
  Lipschitz, so `Φ_ε = P_{T'-t} g_ε + ∫ P_{s-t} h_ε` is a classical solution, and its Lipschitz
  constant in `x` depends only on the sup bounds (`|∂ₖ P_r f| ≤ M/√(2r)`), not on `ε`;
* `e = w - Φ_ε` solves `-∂ₜe - Δe = h - h_ε`, small on a ball, bounded by `2M_h` outside; the
  barrier `δ(1 + T' - t) + 2M_h ∫ P χ + 2M_w P χ` with `χ = 1 - cutoff R` dominates `±e`
  (maximum principle);
* the barrier at a fixed point is `≤ δ(1+T') + C/ρ²` by a Gaussian tail bound.
-/

@[expose] public section

open Real Set Filter Topology Metric MeasureTheory
open scoped ContDiff
open MathlibExt.Probability.FokkerPlanck

namespace MathlibExt.GameTheory.MFGUniqueness

variable {d : ℕ}

/-! ### Gaussian tails -/

theorem integral_heatD_sub_eq (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) {r : ℝ} :
    ∫ y, g (x - y) * heatD (x - y) r = ∫ v, g v * heatD v r :=
  integral_sub_left_eq_self (fun v => g v * heatD v r) volume x

/-- **Quadratic-envelope bound.** If `|f y - c| ≤ α + β ‖x - y‖²` for all `y` (`f` measurable and
bounded, `β ≥ 0`), then `|Pᵣ f(x) - c| ≤ α + 2 d β r`. -/
theorem abs_initTerm_sub_const_le {f : (Fin d → ℝ) → ℝ} (hf : AEStronglyMeasurable f) {M : ℝ}
    (hM : ∀ y, |f y| ≤ M) {x : Fin d → ℝ} {c α β : ℝ} (hβ : 0 ≤ β)
    (hle : ∀ y, |f y - c| ≤ α + β * ‖x - y‖ ^ 2) {r : ℝ} (hr : 0 < r) :
    |initTerm f x r - c| ≤ α + 2 * d * β * r := by
  have hK : ∫ y : Fin d → ℝ, heatD (x - y) r = 1 := by
    rw [integral_sub_left_eq_self (fun v => heatD v r) volume x, integral_heatD hr]
  have hc : c = ∫ y, c * heatD (x - y) r := by rw [integral_const_mul, hK, mul_one]
  have hi1 : Integrable (fun y => f y * heatD (x - y) r) :=
    (integrable_heatD hr x).bdd_mul hf (ae_of_all _ fun w => by
      simpa only [Real.norm_eq_abs] using hM w)
  have hi2 : Integrable (fun y => c * heatD (x - y) r) := (integrable_heatD hr x).const_mul _
  have hsq : Integrable (fun y : Fin d → ℝ => ‖x - y‖ ^ 2 * heatD (x - y) r) :=
    (integrable_norm_sq_heatD hr).comp_sub_left x
  have hi3 : Integrable (fun y => α * heatD (x - y) r + β * (‖x - y‖ ^ 2 * heatD (x - y) r)) :=
    ((integrable_heatD hr x).const_mul α).add (hsq.const_mul β)
  rw [initTerm_eq_integral_heatD _ hr, hc, ← integral_sub hi1 hi2]
  calc |∫ y, (f y * heatD (x - y) r - c * heatD (x - y) r)|
      ≤ ∫ y, |f y * heatD (x - y) r - c * heatD (x - y) r| := abs_integral_le_integral_abs
    _ ≤ ∫ y, (α * heatD (x - y) r + β * (‖x - y‖ ^ 2 * heatD (x - y) r)) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hi3
          (ae_of_all _ fun y => ?_)
        simp only
        rw [← sub_mul, abs_mul, abs_of_nonneg (heatD_nonneg' hr _)]
        have := mul_le_mul_of_nonneg_right (hle y) (heatD_nonneg' hr (x - y))
        linarith
    _ = α + β * ∫ v : Fin d → ℝ, ‖v‖ ^ 2 * heatD v r := by
        rw [integral_add ((integrable_heatD hr x).const_mul α) (hsq.const_mul β),
          integral_const_mul, integral_const_mul, hK, mul_one,
          integral_sub_left_eq_self (fun v : Fin d → ℝ => ‖v‖ ^ 2 * heatD v r) volume x]
    _ ≤ α + β * (2 * d * r) := by gcongr; exact integral_norm_sq_heatD_le hr
    _ = _ := by ring

/-- **Gaussian tail.** If `|f| ≤ M` and `f = 0` on the open ball of radius `ρ` around `x`, then
`|Pᵣ f(x)| ≤ 2 d M r / ρ²`. -/
theorem abs_initTerm_le_of_eq_zero_near {f : (Fin d → ℝ) → ℝ} (hf : AEStronglyMeasurable f)
    {M : ℝ} (hM : ∀ y, |f y| ≤ M) {x : Fin d → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (h0 : ∀ y, ‖x - y‖ < ρ → f y = 0) {r : ℝ} (hr : 0 < r) :
    |initTerm f x r| ≤ 2 * d * (M / ρ ^ 2) * r := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x)
  have := abs_initTerm_sub_const_le hf hM (x := x) (c := 0) (α := 0) (β := M / ρ ^ 2) (by positivity)
    (fun y => ?_) hr
  · simpa using this
  rw [sub_zero, zero_add]
  rcases lt_or_ge ‖x - y‖ ρ with hy | hy
  · rw [h0 y hy, abs_zero]; positivity
  · calc |f y| ≤ M := hM y
      _ = M / ρ ^ 2 * ρ ^ 2 := by field_simp
      _ ≤ M / ρ ^ 2 * ‖x - y‖ ^ 2 := by gcongr

/-- **Local uniform approximation of the identity** for a jointly continuous bounded `f`: on
`closedBall 0 R × [0, T₁]`, `|P_ε f(·, s) - f(·, s)| ≤ δ` once `ε` is small. -/
theorem exists_abs_initTerm_sub_le {f : (Fin d → ℝ) → ℝ → ℝ}
    (hf : Continuous fun q : (Fin d → ℝ) × ℝ => f q.1 q.2) {M : ℝ} (hM : ∀ y s, |f y s| ≤ M)
    (R T₁ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ x ∈ closedBall (0 : Fin d → ℝ) R, ∀ s ∈ Icc 0 T₁,
      |initTerm (fun y => f y s) x ε - f x s| ≤ δ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  set K := closedBall (0 : Fin d → ℝ) (R + 1) ×ˢ Icc 0 T₁
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have huc := hK.uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨ρ₀, hρ₀, hρ⟩ := huc (δ / 2) (by positivity)
  set ρ := min ρ₀ 1
  have hρpos : 0 < ρ := lt_min hρ₀ one_pos
  refine ⟨δ * ρ ^ 2 / (8 * (d + 1) * (M + 1)), by positivity, fun ε hε x hx s hs => ?_⟩
  have hfs : Continuous fun y => f y s := hf.comp (continuous_id.prodMk continuous_const)
  have key := abs_initTerm_sub_const_le hfs.aestronglyMeasurable (fun y => hM y s) (x := x)
    (c := f x s) (α := δ / 2) (β := 2 * M / ρ ^ 2) (by positivity) (fun y => ?_) hε.1
  · refine key.trans ?_
    have hε2 := hε.2
    have hd : (d : ℝ) ≤ d + 1 := by linarith
    have hMM : M ≤ M + 1 := by linarith
    have : 2 * d * (2 * M / ρ ^ 2) * ε ≤ δ / 2 := by
      rw [show 2 * (d : ℝ) * (2 * M / ρ ^ 2) * ε = 4 * d * M * ε / ρ ^ 2 by ring,
        div_le_iff₀ (by positivity)]
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have hε0 : 0 ≤ ε := hε.1.le
      calc 4 * (d : ℝ) * M * ε ≤ 4 * (d + 1) * (M + 1) * ε := by gcongr
        _ ≤ 4 * (d + 1) * (M + 1) * (δ * ρ ^ 2 / (8 * (d + 1) * (M + 1))) := by gcongr
        _ = δ / 2 * ρ ^ 2 := by field_simp; ring
    linarith
  rcases lt_or_ge ‖x - y‖ ρ with hy | hy
  · have hxK : (x, s) ∈ K := ⟨closedBall_subset_closedBall (by linarith) hx, hs⟩
    have hyK : (y, s) ∈ K := by
      refine ⟨?_, hs⟩
      rw [mem_closedBall_zero_iff] at hx ⊢
      calc ‖y‖ = ‖x - (x - y)‖ := by abel_nf
        _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
        _ ≤ R + 1 := by linarith [min_le_right ρ₀ 1]
    have hdist : dist (y, s) (x, s) < ρ₀ := by
      rw [Prod.dist_eq, dist_self, dist_eq_norm, norm_sub_rev]
      simpa using hy.trans_le (min_le_left _ _)
    have := hρ (y, s) hyK (x, s) hxK hdist
    rw [Real.dist_eq] at this
    have : 0 ≤ 2 * M / ρ ^ 2 * ‖x - y‖ ^ 2 := by positivity
    linarith
  · have h1 : |f y s - f x s| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hM y s, hM x s])
    have h2 : 2 * M ≤ 2 * M / ρ ^ 2 * ‖x - y‖ ^ 2 := by
      calc 2 * M = 2 * M / ρ ^ 2 * ρ ^ 2 := by field_simp
        _ ≤ _ := by gcongr
    linarith

/-! ### Lipschitz bounds that use only the sup norm -/

/-- `Pᵣ f` is `d M / √(2r)`-Lipschitz for `|f| ≤ M` (no regularity of `f` beyond continuity). -/
theorem abs_initTerm_sub_initTerm_le_of_bdd {f : (Fin d → ℝ) → ℝ} (hc : Continuous f) {M : ℝ}
    (hM : ∀ y, |f y| ≤ M) {r : ℝ} (hr : 0 < r) (y y' : Fin d → ℝ) :
    |initTerm f y r - initTerm f y' r| ≤ d * (M / √(2 * r)) * ‖y - y'‖ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine abs_sub_le_of_norm_grad_le ((initTerm_contDiff_space hc hM hr).differentiable
    (by simp)) (by positivity) (fun x => ?_) y y'
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  rw [Real.norm_eq_abs]
  exact abs_pderiv_initTerm_le hc hM hr x k

theorem initTerm_eq_integral_shift (f : (Fin d → ℝ) → ℝ) {r : ℝ} (hr : 0 < r) (y : Fin d → ℝ) :
    initTerm f y r = ∫ v, f (y - v) * heatD v r := by
  rw [initTerm_eq_integral_heatD _ hr]
  have := integral_sub_left_eq_self (fun v => f (y - v) * heatD v r) volume y
  simp only [sub_sub_cancel] at this
  exact this

/-! ### The mollified source -/

/-- The source mollified in space: `h_ε(·, s) = P_ε h(·, s)`. -/
noncomputable def smoothSrc (h : (Fin d → ℝ) → ℝ → ℝ) (ε : ℝ) (y : Fin d → ℝ) (s : ℝ) : ℝ :=
  initTerm (fun z => h z s) y ε

section Smooth

variable {h : (Fin d → ℝ) → ℝ → ℝ} (hh : Continuous fun q : (Fin d → ℝ) × ℝ => h q.1 q.2)
  {M : ℝ} (hM : ∀ y s, |h y s| ≤ M) {ε : ℝ} (hε : 0 < ε)
include hh hM hε

theorem continuous_smoothSrc : Continuous fun q : (Fin d → ℝ) × ℝ => smoothSrc h ε q.1 q.2 := by
  have e : (fun q : (Fin d → ℝ) × ℝ => smoothSrc h ε q.1 q.2) =
      fun q => ∫ v, h (q.1 - v) q.2 * heatD v ε := by
    funext q; exact initTerm_eq_integral_shift _ hε q.1
  rw [e]
  refine continuous_of_dominated (bound := fun v => M * heatD v ε) (fun q => ?_)
    (fun q => ae_of_all _ fun v => ?_) ((integrable_heatD' hε).const_mul M)
    (ae_of_all _ fun v => ?_)
  · exact ((hh.comp ((continuous_const.sub continuous_id).prodMk continuous_const)).measurable.mul
      (measurable_heatD ε)).aestronglyMeasurable
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (heatD_nonneg' hε v)]
    exact mul_le_mul_of_nonneg_right (hM _ _) (heatD_nonneg' hε v)
  · exact (hh.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)).mul
      continuous_const

theorem duhamelSource_smoothSrc :
    DuhamelSource (smoothSrc h ε) M (d * (M / √(2 * ε))) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  have hj := continuous_smoothSrc hh hM hε
  have hs : ∀ s, Continuous fun y => h y s :=
    fun s => hh.comp (continuous_id.prodMk continuous_const)
  refine ⟨fun s => hj.comp (continuous_id.prodMk continuous_const), hj.measurable,
    fun y s => abs_initTerm_le (hs s).aestronglyMeasurable (fun z => hM z s) hε y,
    by positivity, fun y y' s => ?_⟩
  exact abs_initTerm_sub_initTerm_le_of_bdd (hs s) (fun z => hM z s) hε y y'

end Smooth

/-- **Lipschitz bound for the Duhamel term from the sup bound alone**:
`|∫ P h(y) - ∫ P h(y')| ≤ d M √(2(T-t)) ‖y - y'‖` (the Lipschitz constant of `h` is not used). -/
theorem DuhamelSource.abs_duhamel_sub_duhamel_le {h : (Fin d → ℝ) → ℝ → ℝ} {M L : ℝ}
    (H : DuhamelSource h M L) {T t : ℝ} (htT : t ≤ T) (y y' : Fin d → ℝ) :
    |duhamel h T y t - duhamel h T y' t| ≤ d * M * √(2 * (T - t)) * ‖y - y'‖ := by
  have hM0 := H.M_nonneg
  unfold duhamel
  rw [← integral_sub (H.integrableOn_integrand T t y) (H.integrableOn_integrand T t y'),
    ← Real.norm_eq_abs]
  have hint : Integrable (fun s => d * M * ‖y - y'‖ * (1 / √(2 * (s - t))))
      (volume.restrict (Ioc t T)) := (integrableOn_inv_sqrt_sub t T).const_mul _
  refine (norm_integral_le_of_norm_le hint ((ae_restrict_mem measurableSet_Ioc).mono
    fun s hs => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    have := abs_initTerm_sub_initTerm_le_of_bdd (H.cont s) (fun z => H.bdd z s)
      (sub_pos.2 hs.1) y y'
    calc _ ≤ _ := this
      _ = _ := by ring
  · rw [integral_const_mul, show T = t + (T - t) by ring, integral_inv_sqrt_sub (by linarith),
      show t + (T - t) - t = T - t by ring]
    apply le_of_eq; ring

/-! ### The barrier -/

theorem divergence_grad_const (c : ℝ) (x : Fin d → ℝ) :
    divergence (grad fun _ : Fin d → ℝ => c) x = 0 := by
  simp [divergence, grad, pderiv]

/-- The barrier `δ (1 + (T' - t)) + A ∫_{(t,T']} P_{s-t} χ + B P_{T'-t} χ`. -/
noncomputable def barrier (δ A B : ℝ) (χ : (Fin d → ℝ) → ℝ) (T' : ℝ) (x : Fin d → ℝ) (t : ℝ) :
    ℝ :=
  δ * (1 + (T' - t)) + (A * duhamel (fun y _ => χ y) T' x t + B * terminalTerm χ T' x t)

section Barrier

variable {χ : (Fin d → ℝ) → ℝ} (hχc : Continuous χ) (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1)
  {Lχ : ℝ} (hLχ0 : 0 ≤ Lχ) (hLχ : ∀ y y', |χ y - χ y'| ≤ Lχ * ‖y - y'‖)
include hχc hχ0 hχ1 hLχ0 hLχ

theorem duhamelSource_const : DuhamelSource (fun y (_ : ℝ) => χ y) 1 Lχ :=
  ⟨fun _ => hχc, (hχc.comp continuous_fst).measurable,
    fun y _ => abs_le.2 ⟨by linarith [hχ0 y], hχ1 y⟩, hLχ0, fun y y' _ => hLχ y y'⟩

/-- **One-sided comparison with the barrier.** If `e` is continuous and bounded above on
`ℝᵈ × [0, T']`, classical on `ℝᵈ × (0, T')`, with `-∂ₜe - Δe ≤ δ + A χ` and `e(·, T') ≤ δ + B χ`,
then `e ≤ barrier δ A B χ T'` on `ℝᵈ × [0, T']`. -/
theorem le_barrier {e : (Fin d → ℝ) → ℝ → ℝ} {T' Me δ A B : ℝ} (hδ : 0 ≤ δ)
    (hcont : ContinuousOn (fun q : (Fin d → ℝ) × ℝ => e q.1 q.2) (univ ×ˢ Icc 0 T'))
    (hMe : ∀ x, ∀ t ∈ Icc 0 T', e x t ≤ Me)
    (hx : ∀ t ∈ Ioo 0 T', ContDiff ℝ 2 (fun x => e x t))
    (ht : ∀ x, ∀ t ∈ Ioo 0 T', DifferentiableAt ℝ (e x) t)
    (heq : ∀ t ∈ Ioo 0 T', ∀ x, -deriv (e x) t - divergence (grad fun y => e y t) x ≤ δ + A * χ x)
    (hT : ∀ x, e x T' ≤ δ + B * χ x) :
    ∀ x, ∀ t ∈ Icc 0 T', e x t ≤ barrier δ A B χ T' x t := by
  have H := duhamelSource_const hχc hχ0 hχ1 hLχ0 hLχ
  have hχM : ∀ y, |χ y| ≤ 1 := fun y => abs_le.2 ⟨by linarith [hχ0 y], hχ1 y⟩
  -- continuity of the barrier
  have hZc : Continuous fun q : (Fin d → ℝ) × ℝ => barrier δ A B χ T' q.1 q.2 := by
    simp only [barrier]
    exact (continuous_const.mul (continuous_const.add (continuous_const.sub continuous_snd))).add
      ((continuous_const.mul (H.continuous_duhamel (fun _ => continuous_const) T')).add
        (continuous_const.mul (continuous_terminalTerm hχc hχM hLχ0 hLχ T')))
  -- lower bound of the barrier
  have hZlow : ∀ x, ∀ t ∈ Icc 0 T', -(|A| * T' + |B|) ≤ barrier δ A B χ T' x t := by
    intro x t ht
    have h1 : |A * duhamel (fun y (_ : ℝ) => χ y) T' x t| ≤ |A| * T' := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((H.abs_duhamel_le ht.2 x).trans ?_) (abs_nonneg _)
      linarith [ht.1]
    have h2 : |B * terminalTerm χ T' x t| ≤ |B| := by
      rw [abs_mul]
      calc _ ≤ |B| * 1 := mul_le_mul_of_nonneg_left (abs_terminalTerm_le hχc hχM T' t x)
            (abs_nonneg _)
        _ = _ := mul_one _
    have h3 : 0 ≤ δ * (1 + (T' - t)) := mul_nonneg hδ (by linarith [ht.2])
    simp only [barrier]
    have := neg_abs_le (A * duhamel (fun y (_ : ℝ) => χ y) T' x t)
    have := neg_abs_le (B * terminalTerm χ T' x t)
    linarith
  -- regularity of the barrier in the interior
  have hIx : ∀ t ∈ Ioo 0 T', ∀ y, terminalTerm χ T' y t = initTerm χ y (T' - t) :=
    fun t ht y => by simp [terminalTerm, ht.2]
  have hIc : ∀ t ∈ Ioo 0 T', ContDiff ℝ 2 (fun y => initTerm χ y (T' - t)) := fun t ht =>
    (initTerm_contDiff_space hχc hχM (sub_pos.2 ht.2)).of_le (by simp)
  have hDc : ∀ t, ContDiff ℝ 2 (fun y => duhamel (fun y (_ : ℝ) => χ y) T' y t) := fun t => (H.duhamel_contDiff_two T' t).1
  have hZx : ∀ t ∈ Ioo 0 T', ContDiff ℝ 2 (fun x => barrier δ A B χ T' x t) := by
    intro t ht
    simp only [barrier, hIx t ht]
    exact contDiff_const.add ((contDiff_const.mul (hDc t)).add (contDiff_const.mul (hIc t ht)))
  have hZd : ∀ x, ∀ t ∈ Ioo 0 T', HasDerivAt (fun s => barrier δ A B χ T' x s)
      (δ * (-1) + (A * (-χ x - divergence (grad fun y => duhamel (fun y (_ : ℝ) => χ y) T' y t) x) +
        B * -divergence (grad fun y => initTerm χ y (T' - t)) x)) t := by
    intro x t ht
    have h1 : HasDerivAt (fun s => δ * (1 + (T' - s))) (δ * (-1)) t := by
      have := (((hasDerivAt_id t).const_sub T').const_add 1).const_mul δ
      simpa using this
    have h2 := (H.hasDerivAt_duhamel x continuous_const ht.2).const_mul A
    have h3 := (hasDerivAt_terminalTerm hχc hχM x ht.2).const_mul B
    exact h1.add (h2.add h3)
  have hZlap : ∀ t ∈ Ioo 0 T', ∀ x, divergence (grad fun y => barrier δ A B χ T' y t) x =
      A * divergence (grad fun y => duhamel (fun y (_ : ℝ) => χ y) T' y t) x +
        B * divergence (grad fun y => initTerm χ y (T' - t)) x := by
    intro t ht x
    simp only [barrier, hIx t ht]
    rw [divergence_grad_add contDiff_const ((contDiff_const.mul (hDc t)).add
      (contDiff_const.mul (hIc t ht))), divergence_grad_const, zero_add,
      divergence_grad_add (contDiff_const.mul (hDc t)) (contDiff_const.mul (hIc t ht)),
      lap_const_mul (hDc t), lap_const_mul (hIc t ht)]
  have key := le_zero_of_backward_le (w := fun x t => e x t - barrier δ A B χ T' x t)
    (b := fun _ _ _ => 0) (T := T') (B := 0) (M := Me + (|A| * T' + |B|)) le_rfl
    (hcont.sub hZc.continuousOn)
    (fun x t ht => by have := hMe x t ht; have := hZlow x t ht; linarith)
    (fun t ht => (hx t ht).sub (hZx t ht))
    (fun x t ht' => (ht x t ht').sub (hZd x t ht').differentiableAt)
    (fun _ _ _ _ => by simp)
    (by
      intro t ht' x
      simp only [zero_mul, Finset.sum_const_zero, add_zero]
      rw [((ht x t ht').hasDerivAt.fun_sub (hZd x t ht')).deriv,
        divergence_grad_sub (hx t ht') (hZx t ht'), hZlap t ht' x]
      have := heq t ht' x
      linarith)
    (fun x => by
      have h0 : duhamel (fun y (_ : ℝ) => χ y) T' x T' = 0 := DuhamelSource.duhamel_eq_zero (h := fun y (_ : ℝ) => χ y) le_rfl x
      have h1 : terminalTerm χ T' x T' = χ x := by simp [terminalTerm]
      simp only [barrier, h0, h1, sub_self, add_zero, mul_zero, zero_add, mul_one]
      linarith [hT x])
  intro x t ht
  have := key x t ht
  linarith

/-- **Two-sided comparison with the barrier.** -/
theorem abs_le_barrier {e : (Fin d → ℝ) → ℝ → ℝ} {T' Me δ A B : ℝ} (hδ : 0 ≤ δ)
    (hcont : ContinuousOn (fun q : (Fin d → ℝ) × ℝ => e q.1 q.2) (univ ×ˢ Icc 0 T'))
    (hMe : ∀ x, ∀ t ∈ Icc 0 T', |e x t| ≤ Me)
    (hx : ∀ t ∈ Ioo 0 T', ContDiff ℝ 2 (fun x => e x t))
    (ht : ∀ x, ∀ t ∈ Ioo 0 T', DifferentiableAt ℝ (e x) t)
    (heq : ∀ t ∈ Ioo 0 T', ∀ x,
      |-deriv (e x) t - divergence (grad fun y => e y t) x| ≤ δ + A * χ x)
    (hT : ∀ x, |e x T'| ≤ δ + B * χ x) :
    ∀ x, ∀ t ∈ Icc 0 T', |e x t| ≤ barrier δ A B χ T' x t := by
  have h1 := le_barrier hχc hχ0 hχ1 hLχ0 hLχ hδ hcont (fun x t ht => (le_abs_self _).trans
    (hMe x t ht)) hx ht (fun t ht x => (le_abs_self _).trans (heq t ht x))
    (fun x => (le_abs_self _).trans (hT x))
  have h2 := le_barrier hχc hχ0 hχ1 hLχ0 hLχ (e := fun x t => -e x t) hδ (by simpa using hcont.neg)
    (fun x t ht => (neg_le_abs _).trans (hMe x t ht)) (fun t ht => (hx t ht).neg)
    (fun x t ht' => (ht x t ht').neg)
    (by
      intro t ht' x
      have hd : deriv (fun s => -e x s) t = -deriv (e x) t := deriv.fun_neg
      rw [hd, divergence_grad_neg]
      have := neg_abs_le (-deriv (e x) t - divergence (grad fun y => e y t) x)
      have := heq t ht' x
      linarith)
    (fun x => by have := neg_abs_le (e x T'); have := hT x; linarith)
  intro x t ht
  exact abs_le.2 ⟨by linarith [h2 x t ht], h1 x t ht⟩

end Barrier

end MathlibExt.GameTheory.MFGUniqueness
