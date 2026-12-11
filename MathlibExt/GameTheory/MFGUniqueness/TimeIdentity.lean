/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.GameTheory.MeanFieldGameSystem
public import MathlibExt.GameTheory.MFGUniqueness.Cutoff

/-!
# The time identity for two classical solutions of the MFG system
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open MathlibExt.Probability.FokkerPlanck MathlibExt.GameTheory.MeanFieldGameSystem

namespace MathlibExt.GameTheory.MFGUniqueness

variable {d : ℕ}

/-- **The named regularity hypothesis.** The pointwise time derivative of `v` is integrable on
every compact cylinder `B̄(0, r) × [a, b]` with `0 < a ≤ b < T`. -/
def TimeDerivLocallyIntegrable (T : ℝ) (v : (Fin d → ℝ) → ℝ → ℝ) : Prop :=
  ∀ a b r : ℝ, 0 < a → b < T →
    IntegrableOn (fun q : (Fin d → ℝ) × ℝ => deriv (v q.1) q.2) (Metric.closedBall 0 r ×ˢ Icc a b)

variable {F G : (Fin d → ℝ) → ProbabilityMeasure (Fin d → ℝ) → ℝ} {m₀ : (Fin d → ℝ) → ℝ} {T : ℝ}

theorem sol_hasDerivAt_u {u m : (Fin d → ℝ) → ℝ → ℝ}
    {μ : ℝ → ProbabilityMeasure (Fin d → ℝ)} (h : IsMFGClassicalSolution F G m₀ T u m μ)
    (x : Fin d → ℝ) {s : ℝ} (hs : s ∈ Ioo 0 T) : HasDerivAt (u x) (deriv (u x) s) s :=
  (((h.2.2.2.1 x).1.differentiableOn one_ne_zero) s hs).differentiableAt
    (Ioo_mem_nhds hs.1 hs.2) |>.hasDerivAt

theorem sol_hasDerivAt_m {u m : (Fin d → ℝ) → ℝ → ℝ}
    {μ : ℝ → ProbabilityMeasure (Fin d → ℝ)} (h : IsMFGClassicalSolution F G m₀ T u m μ)
    (x : Fin d → ℝ) {s : ℝ} (hs : s ∈ Ioo 0 T) : HasDerivAt (m x) (deriv (m x) s) s :=
  (((h.2.2.2.1 x).2.differentiableOn one_ne_zero) s hs).differentiableAt
    (Ioo_mem_nhds hs.1 hs.2) |>.hasDerivAt

theorem sol_continuousOn_deriv_u {u m : (Fin d → ℝ) → ℝ → ℝ}
    {μ : ℝ → ProbabilityMeasure (Fin d → ℝ)} (h : IsMFGClassicalSolution F G m₀ T u m μ)
    (x : Fin d → ℝ) : ContinuousOn (deriv (u x)) (Ioo 0 T) :=
  (h.2.2.2.1 x).1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl

theorem sol_continuousOn_deriv_m {u m : (Fin d → ℝ) → ℝ → ℝ}
    {μ : ℝ → ProbabilityMeasure (Fin d → ℝ)} (h : IsMFGClassicalSolution F G m₀ T u m μ)
    (x : Fin d → ℝ) : ContinuousOn (deriv (m x)) (Ioo 0 T) :=
  (h.2.2.2.1 x).2.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl

/-- The time derivative of `(u₁ - u₂)(m₁ - m₂)`. -/
noncomputable def timeDerivWN (u₁ m₁ u₂ m₂ : (Fin d → ℝ) → ℝ → ℝ) (x : Fin d → ℝ) (s : ℝ) : ℝ :=
  (deriv (u₁ x) s - deriv (u₂ x) s) * (m₁ x s - m₂ x s) +
    (u₁ x s - u₂ x s) * (deriv (m₁ x) s - deriv (m₂ x) s)

/-- At an interior time the time derivative is the `χ = 1` energy integrand. -/
theorem timeDerivWN_eq {u₁ m₁ u₂ m₂ : (Fin d → ℝ) → ℝ → ℝ}
    {μ₁ μ₂ : ℝ → ProbabilityMeasure (Fin d → ℝ)}
    (h₁ : IsMFGClassicalSolution F G m₀ T u₁ m₁ μ₁)
    (h₂ : IsMFGClassicalSolution F G m₀ T u₂ m₂ μ₂) (χ : (Fin d → ℝ) → ℝ)
    {s : ℝ} (hs : s ∈ Ioo 0 T) (x : Fin d → ℝ) :
    χ x * timeDerivWN u₁ m₁ u₂ m₂ x s =
      energyLHS χ (fun y => u₁ y s) (fun y => u₂ y s) (fun y => m₁ y s) (fun y => m₂ y s)
        (fun y => F y (μ₁ s)) (fun y => F y (μ₂ s)) x := by
  have e1 := h₁.2.2.2.2.2.1 s hs x
  have e2 := h₂.2.2.2.2.2.1 s hs x
  have f1 := h₁.2.2.2.2.2.2.1 s hs x
  have f2 := h₂.2.2.2.2.2.2.1 s hs x
  have d1 : deriv (u₁ x) s = -divergence (grad fun y => u₁ y s) x +
      (∑ i, grad (fun y => u₁ y s) x i ^ 2) / 2 - F x (μ₁ s) := by linarith
  have d2 : deriv (u₂ x) s = -divergence (grad fun y => u₂ y s) x +
      (∑ i, grad (fun y => u₂ y s) x i ^ 2) / 2 - F x (μ₂ s) := by linarith
  rw [timeDerivWN, energyLHS, d1, d2, f1, f2]


theorem cutoff_eq_zero_of_norm {R : ℝ} (hR : 0 < R) {x : Fin d → ℝ}
    (hx : x ∉ Metric.closedBall (0 : Fin d → ℝ) (2 * R)) : cutoff R x = 0 := by
  rw [mem_closedBall_zero_iff, not_le] at hx
  obtain ⟨i, hi⟩ : ∃ i, 2 * R < |x i| := by
    by_contra h
    push Not at h
    exact absurd ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
      rw [Real.norm_eq_abs]; exact h i) (not_le.mpr hx)
  have h1 : (2 * R) ^ 2 < x i ^ 2 := by
    rw [← sq_abs (x i)]; exact pow_lt_pow_left₀ hi (by positivity) two_ne_zero
  have h2 : 2 < sqn x / R ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [sq_le_sqn x i]
  by_contra h
  have := tsupport_prof (subset_tsupport _ h)
  exact absurd this.2 (not_le.mpr h2)

/-- Continuity in space at a fixed time in `[0, T]`, from joint continuity. -/
theorem continuous_of_continuousOn_prod {v : (Fin d → ℝ) → ℝ → ℝ}
    (hv : ContinuousOn (fun q : (Fin d → ℝ) × ℝ => v q.1 q.2) (univ ×ˢ Icc 0 T)) {t : ℝ}
    (ht : t ∈ Icc 0 T) : Continuous (fun x => v x t) := by
  rw [← continuousOn_univ]
  exact hv.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun x _ => ⟨mem_univ _, ht⟩)

/-- Joint integrability of `χ_R ∂ₜ((u₁ - u₂)(m₁ - m₂))` on `ℝᵈ × (a, b]`, from the named
hypothesis. -/
theorem integrable_cutoff_timeDerivWN {u₁ m₁ u₂ m₂ : (Fin d → ℝ) → ℝ → ℝ}
    {μ₁ μ₂ : ℝ → ProbabilityMeasure (Fin d → ℝ)}
    (h₁ : IsMFGClassicalSolution F G m₀ T u₁ m₁ μ₁)
    (h₂ : IsMFGClassicalSolution F G m₀ T u₂ m₂ μ₂)
    (hu₁ : TimeDerivLocallyIntegrable T u₁) (hu₂ : TimeDerivLocallyIntegrable T u₂)
    (hm₁ : TimeDerivLocallyIntegrable T m₁) (hm₂ : TimeDerivLocallyIntegrable T m₂)
    {R a b : ℝ} (hR : 0 < R) (ha : 0 < a) (hb : b < T) :
    Integrable (Function.uncurry fun x s => cutoff R x * timeDerivWN u₁ m₁ u₂ m₂ x s)
      ((volume : Measure (Fin d → ℝ)).prod (volume.restrict (Ioc a b))) := by
  set K : Set ((Fin d → ℝ) × ℝ) := Metric.closedBall 0 (2 * R) ×ˢ Icc a b
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hKsub : K ⊆ univ ×ˢ Icc 0 T := fun q hq => ⟨mem_univ _, ⟨ha.le.trans hq.2.1, by
    linarith [hq.2.2]⟩⟩
  have hcu : ContinuousOn (fun q : (Fin d → ℝ) × ℝ => cutoff R q.1) K :=
    ((contDiff_cutoff R 0).continuous.comp continuous_fst).continuousOn
  have hn : ContinuousOn (fun q : (Fin d → ℝ) × ℝ => m₁ q.1 q.2 - m₂ q.1 q.2) K :=
    (h₁.2.1.sub h₂.2.1).mono hKsub
  have hw : ContinuousOn (fun q : (Fin d → ℝ) × ℝ => u₁ q.1 q.2 - u₂ q.1 q.2) K :=
    (h₁.1.sub h₂.1).mono hKsub
  have i1 := (hu₁ a b (2 * R) ha hb).continuousOn_mul (hcu.mul hn) hK
  have i2 := (hu₂ a b (2 * R) ha hb).continuousOn_mul (hcu.mul hn) hK
  have i3 := (hm₁ a b (2 * R) ha hb).continuousOn_mul (hcu.mul hw) hK
  have i4 := (hm₂ a b (2 * R) ha hb).continuousOn_mul (hcu.mul hw) hK
  have hK' : IntegrableOn (fun q : (Fin d → ℝ) × ℝ =>
      cutoff R q.1 * timeDerivWN u₁ m₁ u₂ m₂ q.1 q.2) K := by
    refine ((i1.sub i2).add (i3.sub i4)).congr_fun (fun q _ => ?_) hK.measurableSet
    simp only [timeDerivWN, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    ring
  have hU : IntegrableOn (fun q : (Fin d → ℝ) × ℝ =>
      cutoff R q.1 * timeDerivWN u₁ m₁ u₂ m₂ q.1 q.2) (univ ×ˢ Ioc a b) := by
    refine (hK'.mono_set (prod_mono le_rfl Ioc_subset_Icc_self)).of_forall_sdiff_eq_zero
      (MeasurableSet.univ.prod measurableSet_Ioc) ?_
    rintro ⟨x, s⟩ ⟨⟨-, hs⟩, hnot⟩
    have hx : x ∉ Metric.closedBall (0 : Fin d → ℝ) (2 * R) := fun hx => hnot ⟨hx, hs⟩
    simp [cutoff_eq_zero_of_norm hR hx]
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hU
  exact hU


/-- `Φ_R(t) = ∫ χ_R (u₁ - u₂)(m₁ - m₂)(·, t)`. -/
noncomputable def energyPhi (R : ℝ) (u₁ m₁ u₂ m₂ : (Fin d → ℝ) → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, cutoff R x * ((u₁ x t - u₂ x t) * (m₁ x t - m₂ x t))

/-- `ψ_R(s)`, the integrated right-hand side of the fixed-time energy identity. -/
noncomputable def energyPsi (R : ℝ) (F : (Fin d → ℝ) → ProbabilityMeasure (Fin d → ℝ) → ℝ)
    (u₁ m₁ u₂ m₂ : (Fin d → ℝ) → ℝ → ℝ) (μ₁ μ₂ : ℝ → ProbabilityMeasure (Fin d → ℝ))
    (s : ℝ) : ℝ :=
  ∫ x, energyRHS (cutoff R) (fun y => u₁ y s) (fun y => u₂ y s) (fun y => m₁ y s)
    (fun y => m₂ y s) (fun y => F y (μ₁ s)) (fun y => F y (μ₂ s)) x

/-- **The time identity** `Φ_R(b) - Φ_R(a) = ∫_a^b ψ_R` for `0 < a ≤ b < T`, from the named
hypothesis (Fubini) and the fixed-time energy identity. -/
theorem energyPhi_sub_eq {u₁ m₁ u₂ m₂ : (Fin d → ℝ) → ℝ → ℝ}
    {μ₁ μ₂ : ℝ → ProbabilityMeasure (Fin d → ℝ)}
    (h₁ : IsMFGClassicalSolution F G m₀ T u₁ m₁ μ₁)
    (h₂ : IsMFGClassicalSolution F G m₀ T u₂ m₂ μ₂)
    (hu₁ : TimeDerivLocallyIntegrable T u₁) (hu₂ : TimeDerivLocallyIntegrable T u₂)
    (hm₁ : TimeDerivLocallyIntegrable T m₁) (hm₂ : TimeDerivLocallyIntegrable T m₂)
    (hF₁ : ∀ s ∈ Ioo 0 T, Continuous fun y => F y (μ₁ s))
    (hF₂ : ∀ s ∈ Ioo 0 T, Continuous fun y => F y (μ₂ s))
    {R a b : ℝ} (hR : 0 < R) (ha : 0 < a) (hab : a ≤ b) (hb : b < T) :
    energyPhi R u₁ m₁ u₂ m₂ b - energyPhi R u₁ m₁ u₂ m₂ a =
      ∫ s in a..b, energyPsi R F u₁ m₁ u₂ m₂ μ₁ μ₂ s := by
  have hIcc : ∀ s ∈ Icc a b, s ∈ Ioo 0 T := fun s hs => ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  -- (1) FTC for each `x`
  have hftc : ∀ x, (u₁ x b - u₂ x b) * (m₁ x b - m₂ x b) - (u₁ x a - u₂ x a) * (m₁ x a - m₂ x a) =
      ∫ s in a..b, timeDerivWN u₁ m₁ u₂ m₂ x s := by
    intro x
    symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s =>
      (u₁ x s - u₂ x s) * (m₁ x s - m₂ x s)) (fun s hs => ?_) ?_
    · rw [uIcc_of_le hab] at hs
      have hs' := hIcc s hs
      have := ((sol_hasDerivAt_u h₁ x hs').sub (sol_hasDerivAt_u h₂ x hs')).mul
        ((sol_hasDerivAt_m h₁ x hs').sub (sol_hasDerivAt_m h₂ x hs'))
      exact this
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab]
      have hsub : Icc a b ⊆ Ioo 0 T := hIcc
      have cu₁ := ((h₁.2.2.2.1 x).1.continuousOn).mono hsub
      have cu₂ := ((h₂.2.2.2.1 x).1.continuousOn).mono hsub
      have cm₁ := ((h₁.2.2.2.1 x).2.continuousOn).mono hsub
      have cm₂ := ((h₂.2.2.2.1 x).2.continuousOn).mono hsub
      exact ((((sol_continuousOn_deriv_u h₁ x).mono hsub).sub ((sol_continuousOn_deriv_u h₂ x).mono hsub)).mul
        (cm₁.sub cm₂)).add ((cu₁.sub cu₂).mul
          (((sol_continuousOn_deriv_m h₁ x).mono hsub).sub ((sol_continuousOn_deriv_m h₂ x).mono hsub)))
  -- (2) integrability of `χ_R (u₁ - u₂)(m₁ - m₂)(·, t)`
  have hint : ∀ t ∈ Icc 0 T, Integrable
      (fun x => cutoff R x * ((u₁ x t - u₂ x t) * (m₁ x t - m₂ x t))) := by
    intro t ht
    have hc : Continuous fun x => cutoff R x * ((u₁ x t - u₂ x t) * (m₁ x t - m₂ x t)) :=
      (contDiff_cutoff R 0).continuous.mul
        (((continuous_of_continuousOn_prod h₁.1 ht).sub (continuous_of_continuousOn_prod h₂.1 ht)).mul
          ((continuous_of_continuousOn_prod h₁.2.1 ht).sub
            (continuous_of_continuousOn_prod h₂.2.1 ht)))
    exact hc.integrable_of_hasCompactSupport (hasCompactSupport_cutoff hR).mul_right
  have hbT : b ∈ Icc 0 T := ⟨(ha.trans_le hab).le, hb.le⟩
  have haT : a ∈ Icc 0 T := ⟨ha.le, (hab.trans_lt hb).le⟩
  rw [energyPhi, energyPhi, ← integral_sub (hint b hbT) (hint a haT)]
  simp_rw [← mul_sub, hftc, ← intervalIntegral.integral_const_mul]
  -- (3) Fubini
  simp_rw [intervalIntegral.integral_of_le hab]
  rw [integral_integral_swap (integrable_cutoff_timeDerivWN h₁ h₂ hu₁ hu₂ hm₁ hm₂ hR ha hb)]
  -- (4) the fixed-time identity
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  have hs' : s ∈ Ioo 0 T := hIcc s (Ioc_subset_Icc_self hs)
  simp_rw [timeDerivWN_eq h₁ h₂ (cutoff R) hs']
  exact integral_energyLHS_eq _ _ _ _ _ _ _ (contDiff_cutoff R 2) (hasCompactSupport_cutoff hR)
    (h₁.2.2.1 s hs').1 (h₂.2.2.1 s hs').1 (h₁.2.2.1 s hs').2 (h₂.2.2.1 s hs').2 (hF₁ s hs') (hF₂ s hs')

end MathlibExt.GameTheory.MFGUniqueness
