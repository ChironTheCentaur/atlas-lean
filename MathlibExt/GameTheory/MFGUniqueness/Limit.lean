/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.GameTheory.MFGUniqueness.Conclusion

/-!
# The limit `R → ∞` of the time identity, and continuity of `Φ` up to the endpoints
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Interval
open MathlibExt.Probability.FokkerPlanck MathlibExt.GameTheory.MeanFieldGameSystem

namespace MathlibExt.GameTheory.MFGUniqueness

variable {d : ℕ}
variable {F G : (Fin d → ℝ) → ProbabilityMeasure (Fin d → ℝ) → ℝ} {m₀ : (Fin d → ℝ) → ℝ} {T : ℝ}

/-- The standing hypotheses on a pair of classical solutions for the conditional argument. -/
structure PairHyp (F G : (Fin d → ℝ) → ProbabilityMeasure (Fin d → ℝ) → ℝ)
    (m₀ : (Fin d → ℝ) → ℝ) (T : ℝ) (u₁ m₁ u₂ m₂ : (Fin d → ℝ) → ℝ → ℝ)
    (μ₁ μ₂ : ℝ → ProbabilityMeasure (Fin d → ℝ)) (B C₀ : ℝ) : Prop where
  h₁ : IsMFGClassicalSolution F G m₀ T u₁ m₁ μ₁
  h₂ : IsMFGClassicalSolution F G m₀ T u₂ m₂ μ₂
  hu₁ : TimeDerivLocallyIntegrable T u₁
  hu₂ : TimeDerivLocallyIntegrable T u₂
  hm₁ : TimeDerivLocallyIntegrable T m₁
  hm₂ : TimeDerivLocallyIntegrable T m₂
  hub₁ : ∀ x, ∀ t ∈ Icc 0 T, |u₁ x t| ≤ B
  hub₂ : ∀ x, ∀ t ∈ Icc 0 T, |u₂ x t| ≤ B
  hgb₁ : ∀ t ∈ Ioo 0 T, ∀ i x, |pderiv i (fun y => u₁ y t) x| ≤ B
  hgb₂ : ∀ t ∈ Ioo 0 T, ∀ i x, |pderiv i (fun y => u₂ y t) x| ≤ B
  hF₁ : ∀ s ∈ Ioo 0 T, Continuous fun y => F y (μ₁ s)
  hF₂ : ∀ s ∈ Ioo 0 T, Continuous fun y => F y (μ₂ s)
  hFb₁ : ∀ s ∈ Ioo 0 T, ∀ x, |F x (μ₁ s)| ≤ C₀
  hFb₂ : ∀ s ∈ Ioo 0 T, ∀ x, |F x (μ₂ s)| ≤ C₀

/-- Scheffé's lemma along a countably generated filter: nonnegative integrable functions converging
a.e. with converging integrals converge in `L¹`. -/
theorem tendsto_integral_abs_sub_of_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ι → α → ℝ} {g : α → ℝ}
    (hf : ∀ i, Integrable (f i) μ) (hfn : ∀ i x, 0 ≤ f i x) (hg : Integrable g μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) l (𝓝 (g x)))
    (hint : Tendsto (fun i => ∫ x, f i x ∂μ) l (𝓝 (∫ x, g x ∂μ))) :
    Tendsto (fun i => ∫ x, |f i x - g x| ∂μ) l (𝓝 0) := by
  have hmin : Tendsto (fun i => ∫ x, min (f i x) (g x) ∂μ) l (𝓝 (∫ x, g x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => |g x|) ?_ ?_ hg.abs ?_
    · exact Eventually.of_forall fun i => (hf i).aestronglyMeasurable.inf hg.aestronglyMeasurable
    · refine Eventually.of_forall fun i => Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · exact le_min (by linarith [hfn i x, abs_nonneg (g x)]) (neg_abs_le _)
      · exact (min_le_right _ _).trans (le_abs_self _)
    · filter_upwards [hlim] with x hx
      simpa using hx.min (tendsto_const_nhds (x := g x))
  have key : ∀ i, ∫ x, |f i x - g x| ∂μ =
      ∫ x, f i x ∂μ + ∫ x, g x ∂μ - 2 * ∫ x, min (f i x) (g x) ∂μ := by
    intro i
    have hm : Integrable (fun x => min (f i x) (g x)) μ := (hf i).inf hg
    have e : (fun x => |f i x - g x|) = fun x => (f i x + g x) - 2 * min (f i x) (g x) := by
      funext x
      rcases le_total (f i x) (g x) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
    have hfg : Integrable (fun x => f i x + g x) μ := (hf i).add hg
    rw [e, integral_sub hfg (hm.const_mul 2), integral_add (hf i) hg, integral_const_mul]
  simp_rw [key]
  have := (hint.add (tendsto_const_nhds (x := ∫ x, g x ∂μ))).sub (hmin.const_mul 2)
  convert this using 2
  ring

/-- Joint continuity gives continuity in time at a fixed point, within `[0, T]`. -/
theorem tendsto_slice {v : (Fin d → ℝ) → ℝ → ℝ}
    (hv : ContinuousOn (fun q : (Fin d → ℝ) × ℝ => v q.1 q.2) (univ ×ˢ Icc 0 T)) (x : Fin d → ℝ)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) :
    Tendsto (fun t => v x t) (𝓝[Icc 0 T] t₀) (𝓝 (v x t₀)) := by
  have h1 : Tendsto (fun t : ℝ => (x, t)) (𝓝[Icc 0 T] t₀) (𝓝[univ ×ˢ Icc 0 T] (x, t₀)) :=
    tendsto_nhdsWithin_iff.mpr ⟨((continuous_const.prodMk continuous_id).tendsto t₀).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun t ht => ⟨mem_univ _, ht⟩⟩
  exact (hv (x, t₀) ⟨mem_univ _, ht₀⟩).tendsto.comp h1

/-- `Φ(t) = ∫ (u₁ - u₂)(m₁ - m₂)(·, t)`. -/
noncomputable def energyPhiLim (u₁ m₁ u₂ m₂ : (Fin d → ℝ) → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, (u₁ x t - u₂ x t) * (m₁ x t - m₂ x t)

/-- `K(s) = ∫ (m₁ - m₂)(F(·, μ₁ s) - F(·, μ₂ s))(·, s)`. -/
noncomputable def energyK (F : (Fin d → ℝ) → ProbabilityMeasure (Fin d → ℝ) → ℝ)
    (m₁ m₂ : (Fin d → ℝ) → ℝ → ℝ) (μ₁ μ₂ : ℝ → ProbabilityMeasure (Fin d → ℝ)) (s : ℝ) : ℝ :=
  ∫ x, (m₁ x s - m₂ x s) * (F x (μ₁ s) - F x (μ₂ s))

/-- `J(s) = ∫ (m₁ + m₂)/2 |Du₁ - Du₂|²(·, s)`. -/
noncomputable def energyJ (u₁ m₁ u₂ m₂ : (Fin d → ℝ) → ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ x, ∑ i, (m₁ x s + m₂ x s) / 2 *
    (pderiv i (fun y => u₁ y s) x - pderiv i (fun y => u₂ y s) x) ^ 2

section

variable {u₁ m₁ u₂ m₂ : (Fin d → ℝ) → ℝ → ℝ} {μ₁ μ₂ : ℝ → ProbabilityMeasure (Fin d → ℝ)}
  {B C₀ : ℝ}

theorem PairHyp.continuous_wn (P : PairHyp F G m₀ T u₁ m₁ u₂ m₂ μ₁ μ₂ B C₀) {t : ℝ}
    (ht : t ∈ Icc 0 T) : Continuous fun x => (u₁ x t - u₂ x t) * (m₁ x t - m₂ x t) :=
  ((continuous_of_continuousOn_prod P.h₁.1 ht).sub (continuous_of_continuousOn_prod P.h₂.1 ht)).mul
    ((continuous_of_continuousOn_prod P.h₁.2.1 ht).sub (continuous_of_continuousOn_prod P.h₂.2.1 ht))

theorem PairHyp.abs_n_le (P : PairHyp F G m₀ T u₁ m₁ u₂ m₂ μ₁ μ₂ B C₀) {t : ℝ}
    (ht : t ∈ Icc 0 T) (x : Fin d → ℝ) : |m₁ x t - m₂ x t| ≤ m₁ x t + m₂ x t := by
  rw [abs_le]
  constructor <;> linarith [(P.h₁.2.2.2.2.1 t ht).1 x, (P.h₂.2.2.2.2.1 t ht).1 x]

theorem PairHyp.abs_w_le (P : PairHyp F G m₀ T u₁ m₁ u₂ m₂ μ₁ μ₂ B C₀) {t : ℝ}
    (ht : t ∈ Icc 0 T) (x : Fin d → ℝ) : |u₁ x t - u₂ x t| ≤ 2 * B :=
  (abs_sub _ _).trans (by linarith [P.hub₁ x t ht, P.hub₂ x t ht])

theorem PairHyp.integrable_wn (P : PairHyp F G m₀ T u₁ m₁ u₂ m₂ μ₁ μ₂ B C₀) {t : ℝ}
    (ht : t ∈ Icc 0 T) : Integrable fun x => (u₁ x t - u₂ x t) * (m₁ x t - m₂ x t) := by
  have i1 := (sol_density P.h₁ ht).1
  have i2 := (sol_density P.h₂ ht).1
  refine integrable_of_le_mul (S := fun x => m₁ x t + m₂ x t) (c := 2 * B) (P.continuous_wn ht)
    (i1.add i2) fun x => ?_
  rw [abs_mul]
  exact mul_le_mul (P.abs_w_le ht x) (P.abs_n_le ht x) (abs_nonneg _)
    (by linarith [abs_nonneg (u₁ x t - u₂ x t), P.abs_w_le ht x])

/-- `Φ_R(t) → Φ(t)` as `R = n + 1 → ∞`. -/
theorem PairHyp.energyPhi_tendsto (P : PairHyp F G m₀ T u₁ m₁ u₂ m₂ μ₁ μ₂ B C₀) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    Tendsto (fun n : ℕ => energyPhi ((n : ℝ) + 1) u₁ m₁ u₂ m₂ t) atTop
      (𝓝 (energyPhiLim u₁ m₁ u₂ m₂ t)) := by
  refine tendsto_integral_of_dominated_convergence
    (fun x => |(u₁ x t - u₂ x t) * (m₁ x t - m₂ x t)|)
    (fun n => ((contDiff_cutoff _ 0).continuous.mul (P.continuous_wn ht)).aestronglyMeasurable)
    (P.integrable_wn ht).abs (fun n => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoff_nonneg _ x)]
    exact mul_le_of_le_one_left (abs_nonneg _) (cutoff_le_one _ x)
  · have := ((cutoff_tendsto_one x).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1:ℝ))))).mul_const
      ((u₁ x t - u₂ x t) * (m₁ x t - m₂ x t))
    simpa using this

/-- `ψ_R` is integrable on `[a, b] ⊂ (0, T)` (from the named hypothesis, by Fubini). -/
theorem PairHyp.intervalIntegrable_energyPsi (P : PairHyp F G m₀ T u₁ m₁ u₂ m₂ μ₁ μ₂ B C₀)
    {R a b : ℝ} (hR : 0 < R) (ha : 0 < a) (hab : a ≤ b) (hb : b < T) :
    IntervalIntegrable (energyPsi R F u₁ m₁ u₂ m₂ μ₁ μ₂) volume a b := by
  have hI := (integrable_cutoff_timeDerivWN P.h₁ P.h₂ P.hu₁ P.hu₂ P.hm₁ P.hm₂ hR ha
    hb).integral_prod_right
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, IntegrableOn]
  refine hI.congr ?_
  refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs => ?_
  have hs' : s ∈ Ioo 0 T := ⟨ha.trans hs.1, hs.2.trans_lt hb⟩
  simp only [Function.uncurry_apply_pair]
  simp_rw [timeDerivWN_eq P.h₁ P.h₂ (cutoff R) hs']
  exact integral_energyLHS_eq _ _ _ _ _ _ _ (contDiff_cutoff R 2) (hasCompactSupport_cutoff hR)
    (P.h₁.2.2.1 s hs').1 (P.h₂.2.2.1 s hs').1 (P.h₁.2.2.1 s hs').2 (P.h₂.2.2.1 s hs').2
    (P.hF₁ s hs') (P.hF₂ s hs')

/-- Fixed-time bound and limit of `ψ_R(s)`. -/
theorem PairHyp.psi_facts (P : PairHyp F G m₀ T u₁ m₁ u₂ m₂ μ₁ μ₂ B C₀) {A : ℝ} (hA : 0 ≤ A)
    (hcut : ∀ {R : ℝ}, 0 < R → ∀ i x, |pderiv i (cutoff (d := d) R) x| ≤ 4 * A / R ∧
      |pderiv i (pderiv i (cutoff (d := d) R)) x| ≤ 18 * A / R ^ 2)
    {s : ℝ} (hs : s ∈ Ioo 0 T) :
    (∀ R, 1 ≤ R → |energyPsi R F u₁ m₁ u₂ m₂ μ₁ μ₂ s| ≤ psiBound d A B C₀) ∧
      Tendsto (fun n : ℕ => energyPsi ((n : ℝ) + 1) F u₁ m₁ u₂ m₂ μ₁ μ₂ s) atTop
        (𝓝 (-energyK F m₁ m₂ μ₁ μ₂ s - energyJ u₁ m₁ u₂ m₂ s)) := by
  have hsI : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
  obtain ⟨i1, t1, -⟩ := sol_density P.h₁ hsI
  obtain ⟨i2, t2, -⟩ := sol_density P.h₂ hsI
  exact fixedTime_psi hA hcut (P.h₁.2.2.1 s hs).1 (P.h₂.2.2.1 s hs).1 (P.h₁.2.2.1 s hs).2
    (P.h₂.2.2.1 s hs).2 (P.hF₁ s hs) (P.hF₂ s hs) (fun x => P.hub₁ x s hsI)
    (fun x => P.hub₂ x s hsI) (P.hgb₁ s hs) (P.hgb₂ s hs) (fun x => (P.h₁.2.2.2.2.1 s hsI).1 x)
    (fun x => (P.h₂.2.2.2.2.1 s hsI).1 x) i1 i2 t1 t2 (P.hFb₁ s hs) (P.hFb₂ s hs)

/-- **The energy identity in the limit**: for `0 < a ≤ b < T`,
`Φ(b) - Φ(a) = ∫_a^b (-K - J)`, and `-K - J` is integrable on `[a, b]`. -/
theorem PairHyp.energyPhiLim_sub_eq (P : PairHyp F G m₀ T u₁ m₁ u₂ m₂ μ₁ μ₂ B C₀)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < T) :
    IntervalIntegrable (fun s => -energyK F m₁ m₂ μ₁ μ₂ s - energyJ u₁ m₁ u₂ m₂ s) volume a b ∧
    energyPhiLim u₁ m₁ u₂ m₂ b - energyPhiLim u₁ m₁ u₂ m₂ a =
      ∫ s in a..b, (-energyK F m₁ m₂ μ₁ μ₂ s - energyJ u₁ m₁ u₂ m₂ s) := by
  obtain ⟨A, hA, hcut⟩ := cutoff_deriv_bounds (d := d)
  have hmem : ∀ s ∈ Ι a b, s ∈ Ioo 0 T := fun s hs => by
    rw [uIoc_of_le hab] at hs
    exact ⟨ha.trans hs.1, hs.2.trans_lt hb⟩
  have hn1 : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hn1' : ∀ n : ℕ, (1 : ℝ) ≤ (n : ℝ) + 1 := fun n => by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (energyPsi ((n : ℝ) + 1) F u₁ m₁ u₂ m₂ μ₁ μ₂)
      (volume.restrict (Ι a b)) := fun n =>
    (P.intervalIntegrable_energyPsi (hn1 n) ha hab hb).def'.aestronglyMeasurable
  have hlimae : ∀ᵐ s ∂(volume.restrict (Ι a b)),
      Tendsto (fun n : ℕ => energyPsi ((n : ℝ) + 1) F u₁ m₁ u₂ m₂ μ₁ μ₂ s) atTop
        (𝓝 (-energyK F m₁ m₂ μ₁ μ₂ s - energyJ u₁ m₁ u₂ m₂ s)) :=
    (ae_restrict_mem measurableSet_uIoc).mono fun s hs => (P.psi_facts hA hcut (hmem s hs)).2
  have hint : IntervalIntegrable (fun s => -energyK F m₁ m₂ μ₁ μ₂ s - energyJ u₁ m₁ u₂ m₂ s)
      volume a b := by
    refine intervalIntegrable_iff.mpr (IntegrableOn.of_bound
      ((measure_mono uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top)
      (aestronglyMeasurable_of_tendsto_ae atTop hmeas hlimae) (psiBound d A B C₀) ?_)
    refine (ae_restrict_mem measurableSet_uIoc).mono fun s hs => ?_
    have hf := P.psi_facts hA hcut (hmem s hs)
    rw [Real.norm_eq_abs]
    exact le_of_tendsto hf.2.abs (Eventually.of_forall fun n => hf.1 _ (hn1' n))
  refine ⟨hint, ?_⟩
  have hR : Tendsto (fun n : ℕ => ∫ s in a..b, energyPsi ((n : ℝ) + 1) F u₁ m₁ u₂ m₂ μ₁ μ₂ s)
      atTop (𝓝 (∫ s in a..b, (-energyK F m₁ m₂ μ₁ μ₂ s - energyJ u₁ m₁ u₂ m₂ s))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => psiBound d A B C₀) (Eventually.of_forall hmeas)
      (Eventually.of_forall fun n => Eventually.of_forall fun s hs => ?_)
      intervalIntegrable_const (Eventually.of_forall fun s hs => (P.psi_facts hA hcut (hmem s hs)).2)
    rw [Real.norm_eq_abs]
    exact (P.psi_facts hA hcut (hmem s hs)).1 _ (hn1' n)
  have hL : Tendsto (fun n : ℕ => energyPhi ((n : ℝ) + 1) u₁ m₁ u₂ m₂ b -
      energyPhi ((n : ℝ) + 1) u₁ m₁ u₂ m₂ a) atTop
      (𝓝 (energyPhiLim u₁ m₁ u₂ m₂ b - energyPhiLim u₁ m₁ u₂ m₂ a)) :=
    (P.energyPhi_tendsto ⟨(ha.trans_le hab).le, hb.le⟩).sub
      (P.energyPhi_tendsto ⟨ha.le, (hab.trans_lt hb).le⟩)
  refine tendsto_nhds_unique hL (hR.congr fun n => ?_)
  exact (energyPhi_sub_eq P.h₁ P.h₂ P.hu₁ P.hu₂ P.hm₁ P.hm₂ P.hF₁ P.hF₂ (hn1 n) ha hab hb).symm

/-- `Φ` is continuous on `[0, T]` (Scheffé for the densities, dominated convergence for `u`). -/
theorem PairHyp.continuousOn_energyPhiLim (P : PairHyp F G m₀ T u₁ m₁ u₂ m₂ μ₁ μ₂ B C₀) :
    ContinuousOn (energyPhiLim u₁ m₁ u₂ m₂) (Icc 0 T) := by
  intro t₀ ht₀
  rw [ContinuousWithinAt, ← tendsto_sub_nhds_zero_iff]
  set l := 𝓝[Icc 0 T] t₀
  have hev : ∀ᶠ t in l, t ∈ Icc 0 T := self_mem_nhdsWithin
  -- `L¹` convergence of the densities (Scheffé)
  have hsch : ∀ {m : (Fin d → ℝ) → ℝ → ℝ} {u : (Fin d → ℝ) → ℝ → ℝ}
      {μ : ℝ → ProbabilityMeasure (Fin d → ℝ)}, IsMFGClassicalSolution F G m₀ T u m μ →
      Tendsto (fun t => ∫ x, |m x (max 0 (min t T)) - m x t₀|) l (𝓝 0) := by
    intro m u μ h
    have hc : ∀ t, max 0 (min t T) ∈ Icc 0 T := fun t =>
      ⟨le_max_left _ _, max_le (ht₀.1.trans ht₀.2) (min_le_right _ _)⟩
    refine tendsto_integral_abs_sub_of_tendsto (fun t => (sol_density h (hc t)).1)
      (fun t x => (h.2.2.2.2.1 _ (hc t)).1 x) (sol_density h ht₀).1 (Eventually.of_forall fun x => ?_) ?_
    · have h1 := tendsto_slice h.2.1 x ht₀
      refine h1.congr' ?_
      filter_upwards [hev] with t ht
      rw [max_eq_right (le_min ht.1 (ht₀.1.trans ht₀.2)), min_eq_left ht.2]
    · simp_rw [(sol_density h (hc _)).2.1, (sol_density h ht₀).2.1]
      exact tendsto_const_nhds
  have hproj : ∀ᶠ t in l, max 0 (min t T) = t := by
    filter_upwards [hev] with t ht
    rw [max_eq_right (le_min ht.1 (ht₀.1.trans ht₀.2)), min_eq_left ht.2]
  have hs1 : Tendsto (fun t => ∫ x, |m₁ x t - m₁ x t₀|) l (𝓝 0) :=
    (hsch P.h₁).congr' (hproj.mono fun t ht => by rw [ht])
  have hs2 : Tendsto (fun t => ∫ x, |m₂ x t - m₂ x t₀|) l (𝓝 0) :=
    (hsch P.h₂).congr' (hproj.mono fun t ht => by rw [ht])
  -- dominated convergence for the `u`-part
  have hn₀ := (sol_density P.h₁ ht₀).1.sub (sol_density P.h₂ ht₀).1
  have hw : Tendsto (fun t => ∫ x, |m₁ x t₀ - m₂ x t₀| * |(u₁ x t - u₂ x t) - (u₁ x t₀ - u₂ x t₀)|)
      l (𝓝 0) := by
    have hlim := tendsto_integral_filter_of_dominated_convergence
      (μ := (volume : Measure (Fin d → ℝ))) (l := l)
      (F := fun t x => |m₁ x t₀ - m₂ x t₀| * |(u₁ x t - u₂ x t) - (u₁ x t₀ - u₂ x t₀)|)
      (f := fun _ => 0) (fun x => |m₁ x t₀ - m₂ x t₀| * (4 * B)) ?_ ?_ (hn₀.abs.mul_const _) ?_
    · simpa using hlim
    · filter_upwards [hev] with t ht
      exact ((continuous_of_continuousOn_prod P.h₁.2.1 ht₀).sub
        (continuous_of_continuousOn_prod P.h₂.2.1 ht₀)).abs.mul
        (((continuous_of_continuousOn_prod P.h₁.1 ht).sub
          (continuous_of_continuousOn_prod P.h₂.1 ht)).sub
          ((continuous_of_continuousOn_prod P.h₁.1 ht₀).sub
            (continuous_of_continuousOn_prod P.h₂.1 ht₀))).abs |>.aestronglyMeasurable
    · filter_upwards [hev] with t ht
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact (abs_sub _ _).trans (by linarith [P.abs_w_le ht x, P.abs_w_le ht₀ x])
    · refine Eventually.of_forall fun x => ?_
      have h1 := ((tendsto_slice P.h₁.1 x ht₀).sub (tendsto_slice P.h₂.1 x ht₀)).sub
        (tendsto_const_nhds (x := u₁ x t₀ - u₂ x t₀))
      have h2 := (h1.abs.const_mul |m₁ x t₀ - m₂ x t₀|)
      simpa using h2
  -- the squeeze
  have hsum := ((hs1.add hs2).const_mul (2 * B)).add hw
  simp only [add_zero, mul_zero] at hsum
  refine squeeze_zero_norm' ?_ hsum
  filter_upwards [hev] with t ht
  have i1t := (sol_density P.h₁ ht).1
  have i2t := (sol_density P.h₂ ht).1
  have i10 := (sol_density P.h₁ ht₀).1
  have i20 := (sol_density P.h₂ ht₀).1
  have hA1 : Integrable fun x => |m₁ x t - m₁ x t₀| := (i1t.sub i10).abs
  have hA2 : Integrable fun x => |m₂ x t - m₂ x t₀| := (i2t.sub i20).abs
  have hA3 : Integrable fun x =>
      |m₁ x t₀ - m₂ x t₀| * |(u₁ x t - u₂ x t) - (u₁ x t₀ - u₂ x t₀)| :=
    (hn₀.abs.mul_const (4 * B)).mono'
      ((((continuous_of_continuousOn_prod P.h₁.2.1 ht₀).sub
        (continuous_of_continuousOn_prod P.h₂.2.1 ht₀)).abs.mul
        (((continuous_of_continuousOn_prod P.h₁.1 ht).sub
          (continuous_of_continuousOn_prod P.h₂.1 ht)).sub
          ((continuous_of_continuousOn_prod P.h₁.1 ht₀).sub
            (continuous_of_continuousOn_prod P.h₂.1 ht₀))).abs).aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_abs]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
          (by linarith [P.abs_w_le ht x, P.abs_w_le ht₀ x])) (abs_nonneg _))
  have hsplit : ∫ x, (2 * B * (|m₁ x t - m₁ x t₀| + |m₂ x t - m₂ x t₀|) +
      |m₁ x t₀ - m₂ x t₀| * |(u₁ x t - u₂ x t) - (u₁ x t₀ - u₂ x t₀)|) =
      2 * B * ((∫ x, |m₁ x t - m₁ x t₀|) + ∫ x, |m₂ x t - m₂ x t₀|) +
        ∫ x, |m₁ x t₀ - m₂ x t₀| * |(u₁ x t - u₂ x t) - (u₁ x t₀ - u₂ x t₀)| := by
    have h12 : Integrable fun x => |m₁ x t - m₁ x t₀| + |m₂ x t - m₂ x t₀| := hA1.add hA2
    have h12' : Integrable fun x => 2 * B * (|m₁ x t - m₁ x t₀| + |m₂ x t - m₂ x t₀|) :=
      h12.const_mul _
    rw [integral_add h12' hA3, integral_const_mul, integral_add hA1 hA2]
  rw [energyPhiLim, energyPhiLim, ← integral_sub (P.integrable_wn ht) (P.integrable_wn ht₀),
    ← hsplit]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun x => norm_nonneg _) (((hA1.add hA2).const_mul _).add hA3)
    (Eventually.of_forall fun x => ?_))
  simp only [Real.norm_eq_abs]
  -- pointwise: |w n - w₀ n₀| ≤ 2B(|Δm₁| + |Δm₂|) + |n₀||Δw|
  have e : (u₁ x t - u₂ x t) * (m₁ x t - m₂ x t) - (u₁ x t₀ - u₂ x t₀) * (m₁ x t₀ - m₂ x t₀) =
      (u₁ x t - u₂ x t) * ((m₁ x t - m₁ x t₀) - (m₂ x t - m₂ x t₀)) +
        (m₁ x t₀ - m₂ x t₀) * ((u₁ x t - u₂ x t) - (u₁ x t₀ - u₂ x t₀)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have hw' := P.abs_w_le ht x
  have hd : |(m₁ x t - m₁ x t₀) - (m₂ x t - m₂ x t₀)| ≤ |m₁ x t - m₁ x t₀| + |m₂ x t - m₂ x t₀| :=
    abs_sub _ _
  have : |u₁ x t - u₂ x t| * |(m₁ x t - m₁ x t₀) - (m₂ x t - m₂ x t₀)| ≤
      2 * B * (|m₁ x t - m₁ x t₀| + |m₂ x t - m₂ x t₀|) :=
    mul_le_mul hw' hd (abs_nonneg _) (by linarith [abs_nonneg (u₁ x t - u₂ x t)])
  linarith

end

end MathlibExt.GameTheory.MFGUniqueness
