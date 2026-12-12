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
  have := abs_initTerm_sub_const_le hf hM (x := x) (c := 0) (α := 0) (β := M / ρ ^ 2)
    (by positivity)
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
  have hDc : ∀ t, ContDiff ℝ 2 (fun y => duhamel (fun y (_ : ℝ) => χ y) T' y t) :=
    fun t => (H.duhamel_contDiff_two T' t).1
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
      have h0 : duhamel (fun y (_ : ℝ) => χ y) T' x T' = 0 :=
        DuhamelSource.duhamel_eq_zero (h := fun y (_ : ℝ) => χ y) le_rfl x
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

omit hLχ0 hLχ in
/-- **The barrier is small where `χ` vanishes nearby**: if `χ = 0` on the open `ρ`-ball around
`x`, then `barrier δ A B χ T' x t ≤ δ (1 + T') + (A T' + B) · 2 d T' / ρ²` for `t ∈ [0, T']`. -/
theorem barrier_le_of_eq_zero_near {x : Fin d → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (h0 : ∀ y, ‖x - y‖ < ρ → χ y = 0) {T' δ A B : ℝ} (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {t : ℝ} (ht : t ∈ Icc 0 T') :
    barrier δ A B χ T' x t ≤ δ * (1 + T') + (A * T' + B) * (2 * d * (1 / ρ ^ 2) * T') := by
  have hχM : ∀ y, |χ y| ≤ 1 := fun y => abs_le.2 ⟨by linarith [hχ0 y], hχ1 y⟩
  have hT' : 0 ≤ T' := ht.1.trans ht.2
  have hk : 0 ≤ 2 * d * (1 / ρ ^ 2) := by positivity
  have hP : ∀ r, 0 < r → r ≤ T' → |initTerm χ x r| ≤ 2 * d * (1 / ρ ^ 2) * T' := fun r hr hrT =>
    (abs_initTerm_le_of_eq_zero_near hχc.aestronglyMeasurable hχM hρ h0 hr).trans
      (mul_le_mul_of_nonneg_left hrT hk)
  have h1 : |terminalTerm χ T' x t| ≤ 2 * d * (1 / ρ ^ 2) * T' := by
    unfold terminalTerm
    split_ifs with htT
    · exact hP _ (sub_pos.2 htT) (by linarith [ht.1])
    · rw [h0 x (by simpa using hρ), abs_zero]; positivity
  have h2 : |duhamel (fun y (_ : ℝ) => χ y) T' x t| ≤ 2 * d * (1 / ρ ^ 2) * T' * T' := by
    unfold duhamel
    rw [← Real.norm_eq_abs]
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc t T')
      (f := fun s => initTerm (fun y => χ y) x (s - t)) (C := 2 * d * (1 / ρ ^ 2) * T')
      measure_Ioc_lt_top (fun s hs => by
        rw [Real.norm_eq_abs]
        exact hP _ (sub_pos.2 hs.1) (by linarith [hs.2, ht.1]))
    rw [Real.volume_real_Ioc_of_le ht.2] at this
    refine this.trans (mul_le_mul_of_nonneg_left (by linarith [ht.1]) (by positivity))
  unfold barrier
  have e1 : δ * (1 + (T' - t)) ≤ δ * (1 + T') :=
    mul_le_mul_of_nonneg_left (by linarith [ht.1]) hδ
  have e2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h2) hA
  have e3 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) hB
  nlinarith

end Barrier

/-! ### The far-field cutoff -/

theorem sqn_le_mul_norm_sq (y : Fin d → ℝ) : sqn y ≤ d * ‖y‖ ^ 2 := by
  unfold sqn
  calc ∑ j, y j ^ 2 ≤ ∑ _j : Fin d, ‖y‖ ^ 2 := Finset.sum_le_sum fun j _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (by
          rw [← Real.norm_eq_abs]; exact norm_le_pi_norm y j) 2
    _ = _ := by simp

/-- `χ_R = 1 - cutoff R`: `0` on `|x|² ≤ R²`, `1` outside `closedBall 0 (2R)`. -/
noncomputable def farCut (R : ℝ) (y : Fin d → ℝ) : ℝ := 1 - cutoff R y

theorem continuous_farCut (R : ℝ) : Continuous (farCut (d := d) R) :=
  continuous_const.sub (contDiff_cutoff R 0).continuous

theorem farCut_nonneg (R : ℝ) (y : Fin d → ℝ) : 0 ≤ farCut R y := by
  unfold farCut; linarith [cutoff_le_one R y]

theorem farCut_le_one (R : ℝ) (y : Fin d → ℝ) : farCut R y ≤ 1 := by
  unfold farCut; linarith [cutoff_nonneg R y]

theorem farCut_eq_one {R : ℝ} (hR : 0 < R) {y : Fin d → ℝ}
    (hy : y ∉ closedBall (0 : Fin d → ℝ) (2 * R)) : farCut R y = 1 := by
  simp [farCut, cutoff_eq_zero_of_norm hR hy]

theorem farCut_eq_zero {R : ℝ} (hR : 0 < R) {y : Fin d → ℝ} (hy : sqn y ≤ R ^ 2) :
    farCut R y = 0 := by
  simp [farCut, cutoff_eq_one hR hy]

theorem exists_lip_farCut : ∃ A, 0 ≤ A ∧ ∀ {R : ℝ}, 0 < R → ∀ y y' : Fin d → ℝ,
    |farCut R y - farCut R y'| ≤ d * (4 * A / R) * ‖y - y'‖ := by
  obtain ⟨A, hA0, hA⟩ := cutoff_deriv_bounds (d := d)
  refine ⟨A, hA0, fun {R} hR y y' => ?_⟩
  have := abs_sub_le_of_norm_grad_le ((contDiff_cutoff R 1).differentiable (by simp))
    (B := 4 * A / R) (by positivity) (fun x => (pi_norm_le_iff_of_nonneg (by positivity)).2
      fun i => by rw [Real.norm_eq_abs]; exact (hA hR i x).1) y' y
  unfold farCut
  rw [show 1 - cutoff R y - (1 - cutoff R y') = cutoff R y' - cutoff R y by ring, norm_sub_rev]
  exact this

/-- `χ_R` vanishes on the `ρ`-ball around `x` once `d (‖x‖ + ρ)² ≤ R²`. -/
theorem farCut_eq_zero_near {R : ℝ} (hR : 0 < R) {x : Fin d → ℝ} {ρ : ℝ}
    (hxR : d * (‖x‖ + ρ) ^ 2 ≤ R ^ 2) (y : Fin d → ℝ) (hy : ‖x - y‖ < ρ) : farCut R y = 0 := by
  refine farCut_eq_zero hR ((sqn_le_mul_norm_sq y).trans (le_trans ?_ hxR))
  have hn : ‖y‖ ≤ ‖x‖ + ρ := by
    calc ‖y‖ = ‖x - (x - y)‖ := by abel_nf
      _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  gcongr

/-! ### Lipschitz regularity for a merely bounded source -/

/-- **Pass 1 of the `m`-side.** A bounded continuous classical solution `w` of the backward equation
`-∂ₜw - Δw = h` on `ℝᵈ × (0, T')`, with `h` bounded and jointly continuous (no Lipschitz bound),
is Lipschitz in space at every `t < T'`:
`|w(y, t) - w(y', t)| ≤ d (M_w / √(2(T'-t)) + M_h √(2(T'-t))) ‖y - y'‖`. -/
theorem abs_sub_le_of_backward_bdd {w h : (Fin d → ℝ) → ℝ → ℝ} {T' Mw Mh : ℝ}
    (hw : ContinuousOn (fun q : (Fin d → ℝ) × ℝ => w q.1 q.2) (univ ×ˢ Icc 0 T'))
    (hwM : ∀ x, ∀ t ∈ Icc 0 T', |w x t| ≤ Mw)
    (hwx : ∀ t ∈ Ioo 0 T', ContDiff ℝ 2 (fun x => w x t))
    (hwt : ∀ x, ∀ t ∈ Ioo 0 T', DifferentiableAt ℝ (w x) t)
    (hh : Continuous fun q : (Fin d → ℝ) × ℝ => h q.1 q.2) (hhM : ∀ y s, |h y s| ≤ Mh)
    (heq : ∀ t ∈ Ioo 0 T', ∀ x, -deriv (w x) t - divergence (grad fun y => w y t) x = h x t)
    {t : ℝ} (ht : t ∈ Ico 0 T') (y y' : Fin d → ℝ) :
    |w y t - w y' t| ≤ d * (Mw / √(2 * (T' - t)) + Mh * √(2 * (T' - t))) * ‖y - y'‖ := by
  have hT' : 0 < T' := ht.1.trans_lt ht.2
  have hTmem : T' ∈ Icc 0 T' := ⟨hT'.le, le_rfl⟩
  have hMw0 : 0 ≤ Mw := (abs_nonneg _).trans (hwM 0 T' hTmem)
  have hMh0 : 0 ≤ Mh := (abs_nonneg _).trans (hhM 0 0)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set g : (Fin d → ℝ) → ℝ := fun z => w z T' with hg
  have hgc : Continuous g := continuousOn_univ.1 (hw.comp
    (continuous_id.prodMk continuous_const).continuousOn fun z _ => ⟨mem_univ z, hTmem⟩)
  have hgM : ∀ z, |g z| ≤ Mw := fun z => hwM z T' hTmem
  refine le_of_forall_pos_le_add fun η hη => ?_
  -- parameters
  set C : ℝ := (2 * Mh * T' + 2 * Mw) * (2 * d * T') with hC
  have hC0 : 0 ≤ C := by positivity
  set Q : ℝ := 4 * C / η + 1 with hQ
  have hQ0 : 0 < Q := by positivity
  set ρ : ℝ := √Q with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 hQ0
  have hρ2 : ρ ^ 2 = Q := Real.sq_sqrt hQ0.le
  set δ : ℝ := η / (4 * (1 + T')) with hδ
  have hδ0 : 0 < δ := by positivity
  set X : ℝ := d * (‖y‖ + ‖y'‖ + ρ) ^ 2 with hX
  set R : ℝ := √X + 1 with hR
  have hR0 : 0 < R := by positivity
  have hXR : X ≤ R ^ 2 := by
    have h1 : √X ≤ R := by linarith
    calc X = √X ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  obtain ⟨Aχ, hAχ0, hAχ⟩ := exists_lip_farCut (d := d)
  set χ := farCut (d := d) R
  have hχc := continuous_farCut (d := d) R
  have hχ0 := farCut_nonneg (d := d) R
  have hχ1 := farCut_le_one (d := d) R
  have hLχ0 : 0 ≤ d * (4 * Aχ / R) := by positivity
  have hLχ := hAχ hR0
  -- the mollification scale
  obtain ⟨ε₁, hε₁, hh₁⟩ := exists_abs_initTerm_sub_le hh hhM (2 * R) T' hδ0
  obtain ⟨ε₂, hε₂, hg₂⟩ := exists_abs_initTerm_sub_le (f := fun z (_ : ℝ) => g z)
    (hgc.comp continuous_fst) (fun z _ => hgM z) (2 * R) 0 hδ0
  set ε := min ε₁ ε₂ with hε
  have hε0 : 0 < ε := lt_min hε₁ hε₂
  have hεmem₁ : ε ∈ Ioc 0 ε₁ := ⟨hε0, min_le_left _ _⟩
  have hεmem₂ : ε ∈ Ioc 0 ε₂ := ⟨hε0, min_le_right _ _⟩
  -- the smoothed data and the classical comparison solution
  set gε : (Fin d → ℝ) → ℝ := fun z => initTerm g z ε with hgε
  have hgεc : Continuous gε := (initTerm_contDiff_space hgc hgM hε0).continuous
  have hgεM : ∀ z, |gε z| ≤ Mw := fun z => abs_initTerm_le hgc.aestronglyMeasurable hgM hε0 z
  have hgεL : ∀ z z', |gε z - gε z'| ≤ d * (Mw / √(2 * ε)) * ‖z - z'‖ :=
    abs_initTerm_sub_initTerm_le_of_bdd hgc hgM hε0
  have hgεL0 : 0 ≤ d * (Mw / √(2 * ε)) := by positivity
  have H := duhamelSource_smoothSrc hh hhM hε0
  set hε' := smoothSrc h ε with hhε'
  have hsc : ∀ z, Continuous fun s => hε' z s :=
    fun z => (continuous_smoothSrc hh hhM hε0).comp (continuous_const.prodMk continuous_id)
  set Φ : (Fin d → ℝ) → ℝ → ℝ := fun z s => terminalTerm gε T' z s + duhamel hε' T' z s with hΦ
  have hΦc : Continuous fun q : (Fin d → ℝ) × ℝ => Φ q.1 q.2 :=
    (continuous_terminalTerm hgεc hgεM hgεL0 hgεL T').add (H.continuous_duhamel hsc T')
  have hIx : ∀ s ∈ Ioo 0 T', ∀ z, terminalTerm gε T' z s = initTerm gε z (T' - s) :=
    fun s hs z => by simp [terminalTerm, hs.2]
  have hIc : ∀ s ∈ Ioo 0 T', ContDiff ℝ 2 (fun z => initTerm gε z (T' - s)) := fun s hs =>
    (initTerm_contDiff_space hgεc hgεM (sub_pos.2 hs.2)).of_le (by simp)
  have hDc : ∀ s, ContDiff ℝ 2 (fun z => duhamel hε' T' z s) :=
    fun s => (H.duhamel_contDiff_two T' s).1
  have hΦx : ∀ s ∈ Ioo 0 T', ContDiff ℝ 2 (fun z => Φ z s) := by
    intro s hs
    simp only [hΦ, hIx s hs]
    exact (hIc s hs).add (hDc s)
  have hΦd : ∀ z, ∀ s ∈ Ioo 0 T', HasDerivAt (fun r => Φ z r)
      (-divergence (grad fun y => initTerm gε y (T' - s)) z +
        (-hε' z s - divergence (grad fun y => duhamel hε' T' y s) z)) s :=
    fun z s hs => (hasDerivAt_terminalTerm hgεc hgεM z hs.2).add
      (H.hasDerivAt_duhamel z (hsc z) hs.2)
  have hΦlap : ∀ s ∈ Ioo 0 T', ∀ z, divergence (grad fun y => Φ y s) z =
      divergence (grad fun y => initTerm gε y (T' - s)) z +
        divergence (grad fun y => duhamel hε' T' y s) z := by
    intro s hs z
    simp only [hΦ, hIx s hs]
    exact divergence_grad_add (hIc s hs) (hDc s) z
  -- the error and its barrier bound
  have hbar := abs_le_barrier hχc hχ0 hχ1 hLχ0 hLχ (e := fun z s => w z s - Φ z s)
    (A := 2 * Mh) (B := 2 * Mw) (Me := Mw + Mw + Mh * T') hδ0.le
    (hw.sub hΦc.continuousOn)
    (fun z s hs => by
      have a1 := hwM z s hs
      have a2 := abs_terminalTerm_le hgεc hgεM T' s z
      have a3 := H.abs_duhamel_le hs.2 z
      have a4 : Mh * (T' - s) ≤ Mh * T' := mul_le_mul_of_nonneg_left (by linarith [hs.1]) hMh0
      calc |w z s - Φ z s| ≤ |w z s| + (|terminalTerm gε T' z s| + |duhamel hε' T' z s|) :=
            (abs_sub _ _).trans (add_le_add le_rfl (abs_add_le _ _))
        _ ≤ _ := by linarith)
    (fun s hs => (hwx s hs).sub (hΦx s hs))
    (fun z s hs => (hwt z s hs).sub (hΦd z s hs).differentiableAt)
    (by
      intro s hs z
      rw [((hwt z s hs).hasDerivAt.fun_sub (hΦd z s hs)).deriv,
        divergence_grad_sub (hwx s hs) (hΦx s hs), hΦlap s hs z]
      have he := heq s hs z
      have hval : -(deriv (w z) s - (-divergence (grad fun y => initTerm gε y (T' - s)) z +
          (-hε' z s - divergence (grad fun y => duhamel hε' T' y s) z))) -
          (divergence (grad fun y => w y s) z - (divergence (grad fun y => initTerm gε y (T' - s)) z
            + divergence (grad fun y => duhamel hε' T' y s) z)) = h z s - hε' z s := by
        linarith
      rw [hval]
      by_cases hz : z ∈ closedBall (0 : Fin d → ℝ) (2 * R)
      · have h1 : |h z s - hε' z s| ≤ δ := by
          rw [abs_sub_comm]; exact hh₁ ε hεmem₁ z hz s ⟨hs.1.le, hs.2.le⟩
        have : 0 ≤ 2 * Mh * farCut R z := mul_nonneg (by positivity) (hχ0 z)
        linarith
      · rw [farCut_eq_one hR0 hz, mul_one]
        have a1 := hhM z s
        have a2 := H.bdd z s
        have := abs_sub (h z s) (hε' z s)
        linarith)
    (by
      intro z
      have h0 : duhamel hε' T' z T' = 0 := DuhamelSource.duhamel_eq_zero (h := hε') le_rfl z
      have h1 : terminalTerm gε T' z T' = gε z := by simp [terminalTerm]
      simp only [hΦ, h0, h1, add_zero]
      by_cases hz : z ∈ closedBall (0 : Fin d → ℝ) (2 * R)
      · have h1 : |w z T' - gε z| ≤ δ := by
          rw [abs_sub_comm]; exact hg₂ ε hεmem₂ z hz 0 ⟨le_rfl, le_rfl⟩
        have : 0 ≤ 2 * Mw * farCut R z := mul_nonneg (by positivity) (hχ0 z)
        linarith
      · rw [farCut_eq_one hR0 hz, mul_one]
        have a1 := hgM z
        have a2 := hgεM z
        have := abs_sub (g z) (gε z)
        simp only [hg] at a1 this ⊢
        linarith)
  have hsmall : ∀ z, ‖z‖ ≤ ‖y‖ + ‖y'‖ → |w z t - Φ z t| ≤ η / 2 := by
    intro z hz
    have hzR : d * (‖z‖ + ρ) ^ 2 ≤ R ^ 2 := le_trans (by rw [hX]; gcongr) hXR
    have hb := barrier_le_of_eq_zero_near hχc hχ0 hχ1 hρ0
      (farCut_eq_zero_near hR0 hzR) hδ0.le (by positivity : (0 : ℝ) ≤ 2 * Mh)
      (by positivity : (0 : ℝ) ≤ 2 * Mw) (Ico_subset_Icc_self ht)
    have h1 := hbar z t (Ico_subset_Icc_self ht)
    have e1 : δ * (1 + T') = η / 4 := by rw [hδ]; field_simp
    have e2 : (2 * Mh * T' + 2 * Mw) * (2 * d * (1 / ρ ^ 2) * T') = C / Q := by
      rw [hρ2, hC]; field_simp
    have e3 : C / Q ≤ η / 4 := by
      rw [div_le_iff₀ hQ0, hQ]
      have : η / 4 * (4 * C / η) = C := by field_simp
      nlinarith
    linarith
  have hy := hsmall y (by linarith [norm_nonneg y'])
  have hy' := hsmall y' (by linarith [norm_nonneg y])
  -- the Lipschitz bound of the comparison solution, independent of `ε`
  have hpos : 0 < T' - t := sub_pos.2 ht.2
  have hΦL : |Φ y t - Φ y' t| ≤
      d * (Mw / √(2 * (T' - t)) + Mh * √(2 * (T' - t))) * ‖y - y'‖ := by
    have a1 : |terminalTerm gε T' y t - terminalTerm gε T' y' t| ≤
        d * (Mw / √(2 * (T' - t))) * ‖y - y'‖ := by
      simp only [terminalTerm, ht.2, ite_true]
      exact abs_initTerm_sub_initTerm_le_of_bdd hgεc hgεM hpos y y'
    have a2 := H.abs_duhamel_sub_duhamel_le ht.2.le y y'
    calc |Φ y t - Φ y' t| = |(terminalTerm gε T' y t - terminalTerm gε T' y' t) +
          (duhamel hε' T' y t - duhamel hε' T' y' t)| := by simp only [hΦ]; ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ d * (Mw / √(2 * (T' - t))) * ‖y - y'‖ + d * Mh * √(2 * (T' - t)) * ‖y - y'‖ :=
          add_le_add a1 a2
      _ = _ := by ring
  calc |w y t - w y' t| = |(w y t - Φ y t) - (w y' t - Φ y' t) + (Φ y t - Φ y' t)| := by ring_nf
    _ ≤ |w y t - Φ y t| + |w y' t - Φ y' t| + |Φ y t - Φ y' t| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ _ := by linarith

/-! ### Pass 2: identification with a Lipschitz source, and the time-derivative bound -/

section LipSource

variable {w h : (Fin d → ℝ) → ℝ → ℝ} {T' M L Mw Lg : ℝ} (hT'0 : 0 < T')
  (H : DuhamelSource h M L) (hsc : ∀ y, Continuous fun s => h y s)
  (hw : ContinuousOn (fun q : (Fin d → ℝ) × ℝ => w q.1 q.2) (univ ×ˢ Icc 0 T'))
  (hwM : ∀ x, ∀ t ∈ Icc 0 T', |w x t| ≤ Mw)
  (hwx : ∀ t ∈ Ioo 0 T', ContDiff ℝ 2 (fun x => w x t))
  (hwt : ∀ x, ∀ t ∈ Ioo 0 T', DifferentiableAt ℝ (w x) t)
  (heq : ∀ t ∈ Ioo 0 T', ∀ x, -deriv (w x) t - divergence (grad fun y => w y t) x = h x t)
  (hLg0 : 0 ≤ Lg) (hgL : ∀ y y', |w y T' - w y' T'| ≤ Lg * ‖y - y'‖)
include hT'0 H hsc hw hwM hwx hwt heq hLg0 hgL

/-- **Duhamel identification** of a bounded classical solution of `-∂ₜw - Δw = h` with Lipschitz
source and Lipschitz terminal datum (the `u`-side argument, abstracted). -/
theorem eq_rep_of_backward : ∀ x, ∀ t ∈ Icc 0 T',
    w x t = terminalTerm (fun y => w y T') T' x t + duhamel h T' x t := by
  have hTmem : T' ∈ Icc 0 T' := ⟨hT'0.le, le_rfl⟩
  set g : (Fin d → ℝ) → ℝ := fun z => w z T' with hg
  have hgc : Continuous g := continuousOn_univ.1 (hw.comp
    (continuous_id.prodMk continuous_const).continuousOn fun z _ => ⟨mem_univ z, hTmem⟩)
  have hgM : ∀ z, |g z| ≤ Mw := fun z => hwM z T' hTmem
  have hM0 := H.M_nonneg
  have hrc : Continuous fun q : (Fin d → ℝ) × ℝ =>
      terminalTerm g T' q.1 q.2 + duhamel h T' q.1 q.2 :=
    (continuous_terminalTerm hgc hgM hLg0 hgL T').add (H.continuous_duhamel hsc T')
  have hIx : ∀ s ∈ Ioo 0 T', ∀ z, terminalTerm g T' z s = initTerm g z (T' - s) :=
    fun s hs z => by simp [terminalTerm, hs.2]
  have hIc : ∀ s ∈ Ioo 0 T', ContDiff ℝ 2 (fun z => initTerm g z (T' - s)) := fun s hs =>
    (initTerm_contDiff_space hgc hgM (sub_pos.2 hs.2)).of_le (by simp)
  have hDc : ∀ s, ContDiff ℝ 2 (fun z => duhamel h T' z s) :=
    fun s => (H.duhamel_contDiff_two T' s).1
  have hrx : ∀ s ∈ Ioo 0 T', ContDiff ℝ 2
      (fun z => terminalTerm g T' z s + duhamel h T' z s) := by
    intro s hs
    simp only [hIx s hs]
    exact (hIc s hs).add (hDc s)
  have hrd : ∀ z, ∀ s ∈ Ioo 0 T', HasDerivAt (fun r => terminalTerm g T' z r + duhamel h T' z r)
      (-divergence (grad fun y => initTerm g y (T' - s)) z +
        (-h z s - divergence (grad fun y => duhamel h T' y s) z)) s :=
    fun z s hs => (hasDerivAt_terminalTerm hgc hgM z hs.2).add (H.hasDerivAt_duhamel z (hsc z) hs.2)
  have key := eq_zero_of_backward_eq
    (w := fun x t => w x t - (terminalTerm g T' x t + duhamel h T' x t))
    (b := fun _ _ _ => 0) (T := T') (B := 0) (M := Mw + Mw + M * T') le_rfl
    (hw.sub hrc.continuousOn)
    (fun z s hs => by
      have a1 := hwM z s hs
      have a2 := abs_terminalTerm_le hgc hgM T' s z
      have a3 := H.abs_duhamel_le hs.2 z
      have a4 : M * (T' - s) ≤ M * T' := mul_le_mul_of_nonneg_left (by linarith [hs.1]) hM0
      calc |w z s - (terminalTerm g T' z s + duhamel h T' z s)| ≤
            |w z s| + (|terminalTerm g T' z s| + |duhamel h T' z s|) :=
            (abs_sub _ _).trans (add_le_add le_rfl (abs_add_le _ _))
        _ ≤ _ := by linarith)
    (fun s hs => (hwx s hs).sub (hrx s hs))
    (fun z s hs => (hwt z s hs).sub (hrd z s hs).differentiableAt)
    (fun _ _ _ _ => by simp)
    (by
      intro s hs z
      simp only [zero_mul, Finset.sum_const_zero, add_zero]
      rw [((hwt z s hs).hasDerivAt.fun_sub (hrd z s hs)).deriv,
        divergence_grad_sub (hwx s hs) (hrx s hs)]
      have hlap : divergence (grad fun y => terminalTerm g T' y s + duhamel h T' y s) z =
          divergence (grad fun y => initTerm g y (T' - s)) z +
            divergence (grad fun y => duhamel h T' y s) z := by
        simp only [hIx s hs]
        exact divergence_grad_add (hIc s hs) (hDc s) z
      rw [hlap]
      have := heq s hs z
      linarith)
    (fun z => by
      have h0 : duhamel h T' z T' = 0 := DuhamelSource.duhamel_eq_zero (h := h) le_rfl z
      simp [terminalTerm, h0, hg])
  intro x t ht
  exact sub_eq_zero.1 (key x t ht)

/-- **Time-derivative bound** away from `T'`: for `b < T'`, on `ℝᵈ × (0, b]`,
`|∂ₜw| ≤ d L_g / √(2(T'-b)) + M + d L √(2T')`. -/
theorem abs_deriv_le_of_backward {b : ℝ} (hbT' : b < T') :
    ∀ x, ∀ t ∈ Ioc 0 b, |deriv (w x) t| ≤
      d * (Lg / √(2 * (T' - b))) + M + d * L * √(2 * T') := by
  have hrep := eq_rep_of_backward hT'0 H hsc hw hwM hwx hwt heq hLg0 hgL
  have hTmem : T' ∈ Icc 0 T' := ⟨hT'0.le, le_rfl⟩
  set g : (Fin d → ℝ) → ℝ := fun z => w z T' with hg
  have hgc : Continuous g := continuousOn_univ.1 (hw.comp
    (continuous_id.prodMk continuous_const).continuousOn fun z _ => ⟨mem_univ z, hTmem⟩)
  have hgM : ∀ z, |g z| ≤ Mw := fun z => hwM z T' hTmem
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  intro x t ht
  have ht' : t ∈ Ioo 0 T' := ⟨ht.1, ht.2.trans_lt hbT'⟩
  have hpos : 0 < T' - t := sub_pos.2 ht'.2
  have hrd : HasDerivAt (fun r => terminalTerm g T' x r + duhamel h T' x r)
      (-divergence (grad fun y => initTerm g y (T' - t)) x +
        (-h x t - divergence (grad fun y => duhamel h T' y t) x)) t :=
    (hasDerivAt_terminalTerm hgc hgM x ht'.2).add (H.hasDerivAt_duhamel x (hsc x) ht'.2)
  have hev : (fun s => w x s) =ᶠ[𝓝 t] fun r => terminalTerm g T' x r + duhamel h T' x r := by
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with s hs
    exact hrep x s (Ioo_subset_Icc_self hs)
  have hderiv : deriv (w x) t = -divergence (grad fun y => initTerm g y (T' - t)) x +
      (-h x t - divergence (grad fun y => duhamel h T' y t) x) :=
    (hrd.congr_of_eventuallyEq hev).deriv
  have b1 : |divergence (grad fun y => initTerm g y (T' - t)) x| ≤ d * (Lg / √(2 * (T' - b))) := by
    unfold divergence grad
    calc _ ≤ ∑ i, |pderiv i (fun y => pderiv i (fun y => initTerm g y (T' - t)) y) x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, Lg / √(2 * (T' - b)) := Finset.sum_le_sum fun i _ =>
          (abs_pderiv_pderiv_initTerm_le hgc hgM hLg0 hgL hpos x i i).trans
            (div_le_div_of_nonneg_left hLg0 (by have := sub_pos.2 hbT'; positivity)
              (Real.sqrt_le_sqrt (by linarith [ht.2])))
      _ = _ := by simp
  have b2 : |h x t| ≤ M := H.bdd x t
  have b3 : |divergence (grad fun y => duhamel h T' y t) x| ≤ d * L * √(2 * T') := by
    rw [H.duhamel_laplacian, ← Real.norm_eq_abs]
    have hint : Integrable (fun s => (d : ℝ) * L * (1 / √(2 * (s - t))))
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
      have := H.lip_nonneg
      gcongr
      linarith [ht.1]
  rw [hderiv]
  calc _ ≤ |divergence (grad fun y => initTerm g y (T' - t)) x| +
        (|h x t| + |divergence (grad fun y => duhamel h T' y t) x|) := by
        refine (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]) ?_)
        exact (abs_sub _ _).trans (by rw [abs_neg])
    _ ≤ _ := by linarith

end LipSource

end MathlibExt.GameTheory.MFGUniqueness
