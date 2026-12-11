/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.GameTheory.MFGUniqueness.DensityRep

/-!
# Uniqueness of classical MFG solutions, unconditional (rung V7)

`isMFGClassicalSolution_unique_of_timeDerivLocallyIntegrable` (S2) proves Lasry–Lions uniqueness
from the Wanted's hypotheses plus the named Prop `TimeDerivLocallyIntegrable T` for `u₁, m₁, u₂, m₂`.
The Prop is now discharged in every dimension:

* `d = n + 1`: `timeDerivLocallyIntegrable_u_of_wanted` (V6 `u`-side, `ValueRep`) and
  `timeDerivLocallyIntegrable_m_of_wanted` (V6 `m`-side, `DensityRep`);
* `d = 0`: the state space is one point, so `∂ₜv(x, ·)` is continuous on `(0, T)` for the single
  `x` and bounded on every `[a, b] ⊂ (0, T)` (`timeDerivLocallyIntegrable_of_dim_zero`).

`isMFGClassicalSolution_unique'` has the hypotheses and conclusion of the Wanted
`MeanFieldGameSystemWanted.isMFGClassicalSolution_unique` verbatim.
-/

@[expose] public section

open Real Set Filter Topology Metric MeasureTheory
open MathlibExt.Probability.FokkerPlanck MathlibExt.GameTheory.MeanFieldGameSystem
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace MathlibExt.GameTheory.MFGUniqueness

/-- **The named Prop in dimension `0`.** -/
theorem timeDerivLocallyIntegrable_of_dim_zero {T : ℝ} (hT : 0 < T)
    {v : (Fin 0 → ℝ) → ℝ → ℝ}
    (hc : ContinuousOn (fun q : (Fin 0 → ℝ) × ℝ => v q.1 q.2) (univ ×ˢ Icc 0 T))
    (hd : ∀ x, ContinuousOn (deriv (v x)) (Ioo 0 T)) : TimeDerivLocallyIntegrable T v := by
  intro a b r ha hb
  rcases lt_or_ge b a with hba | hab
  · rw [Icc_eq_empty hba.not_ge, prod_empty]
    exact integrableOn_empty
  have hsub : Icc a b ⊆ Ioo 0 T := fun s hs => ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn ((hd 0).mono hsub)
  have hcont : Continuous (Function.uncurry fun (x : Fin 0 → ℝ) (s : ℝ) => v x (clampT T s)) :=
    hc.comp_continuous (continuous_fst.prodMk ((continuous_clampT T).comp continuous_snd))
      fun q => ⟨mem_univ _, clampT_mem hT.le _⟩
  have hmeas := measurable_deriv_with_param hcont
  have hS : MeasurableSet (closedBall (0 : Fin 0 → ℝ) r ×ˢ Icc a b) :=
    measurableSet_closedBall.prod measurableSet_Icc
  have heq : ∀ q ∈ closedBall (0 : Fin 0 → ℝ) r ×ˢ Icc a b,
      deriv (fun s => v q.1 (clampT T s)) q.2 = deriv (v q.1) q.2 := by
    rintro q ⟨-, hq⟩
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds (ha.trans_le hq.1) (hq.2.trans_lt hb)] with s hs
    rw [clampT_of_mem (Ioo_subset_Icc_self hs)]
  have hI : IntegrableOn (fun q : (Fin 0 → ℝ) × ℝ =>
      deriv (fun s => v q.1 (clampT T s)) q.2) (closedBall 0 r ×ˢ Icc a b) := by
    refine Measure.integrableOn_of_bounded (M := K)
      ((isCompact_closedBall 0 r).prod isCompact_Icc).measure_lt_top.ne
      hmeas.aestronglyMeasurable ((ae_restrict_mem hS).mono fun q hq => ?_)
    rw [heq q hq, Subsingleton.elim q.1 0]
    exact hK q.2 hq.2
  exact hI.congr_fun heq hS

variable {d : ℕ}

/-- **Lasry–Lions uniqueness, unconditional.** The hypotheses and conclusion of the Wanted
`MeanFieldGameSystemWanted.isMFGClassicalSolution_unique`, verbatim. -/
theorem isMFGClassicalSolution_unique'
    (F G : (Fin d → ℝ) → ProbabilityMeasure (Fin d → ℝ) → ℝ) (m₀ : (Fin d → ℝ) → ℝ)
    {T : ℝ} (hT : 0 < T) (C₀ : ℝ)
    (hFb : ∀ x (μ : ProbabilityMeasure (Fin d → ℝ)),
      Integrable (fun y => ‖y‖) (μ : Measure (Fin d → ℝ)) → |F x μ| ≤ C₀)
    (hGb : ∀ x (μ : ProbabilityMeasure (Fin d → ℝ)),
      Integrable (fun y => ‖y‖) (μ : Measure (Fin d → ℝ)) → |G x μ| ≤ C₀)
    (hFL : ∀ x₁ x₂ (μ₁ μ₂ : ProbabilityMeasure (Fin d → ℝ)),
      Integrable (fun y => ‖y‖) (μ₁ : Measure (Fin d → ℝ)) →
      Integrable (fun y => ‖y‖) (μ₂ : Measure (Fin d → ℝ)) →
      |F x₁ μ₁ - F x₂ μ₂| ≤ C₀ * (‖x₁ - x₂‖ + (wasserstein 1 μ₁ μ₂).toReal))
    (hGL : ∀ x₁ x₂ (μ₁ μ₂ : ProbabilityMeasure (Fin d → ℝ)),
      Integrable (fun y => ‖y‖) (μ₁ : Measure (Fin d → ℝ)) →
      Integrable (fun y => ‖y‖) (μ₂ : Measure (Fin d → ℝ)) →
      |G x₁ μ₁ - G x₂ μ₂| ≤ C₀ * (‖x₁ - x₂‖ + (wasserstein 1 μ₁ μ₂).toReal))
    (hm₀ : (∀ x, 0 ≤ m₀ x) ∧ ∫ x, m₀ x = 1 ∧
      (∃ α ∈ Ioc (0 : ℝ) 1, ∃ C, ∀ x y, |m₀ x - m₀ y| ≤ C * ‖x - y‖ ^ α) ∧
      Integrable (fun x => ‖x‖ ^ 2 * m₀ x))
    (hFmono : ∀ μ₁ μ₂ : ProbabilityMeasure (Fin d → ℝ),
      Integrable (fun y => ‖y‖) (μ₁ : Measure (Fin d → ℝ)) →
      Integrable (fun y => ‖y‖) (μ₂ : Measure (Fin d → ℝ)) → μ₁ ≠ μ₂ →
      0 < (∫ x, (F x μ₁ - F x μ₂) ∂(μ₁ : Measure (Fin d → ℝ))) -
        ∫ x, (F x μ₁ - F x μ₂) ∂(μ₂ : Measure (Fin d → ℝ)))
    (hGmono : ∀ μ₁ μ₂ : ProbabilityMeasure (Fin d → ℝ),
      Integrable (fun y => ‖y‖) (μ₁ : Measure (Fin d → ℝ)) →
      Integrable (fun y => ‖y‖) (μ₂ : Measure (Fin d → ℝ)) →
      0 ≤ (∫ x, (G x μ₁ - G x μ₂) ∂(μ₁ : Measure (Fin d → ℝ))) -
        ∫ x, (G x μ₁ - G x μ₂) ∂(μ₂ : Measure (Fin d → ℝ)))
    {u₁ m₁ u₂ m₂ : (Fin d → ℝ) → ℝ → ℝ} {μ₁ μ₂ : ℝ → ProbabilityMeasure (Fin d → ℝ)}
    (h₁ : IsMFGClassicalSolution F G m₀ T u₁ m₁ μ₁)
    (h₂ : IsMFGClassicalSolution F G m₀ T u₂ m₂ μ₂)
    (hbd₁ : ∃ B, ∀ x, (∀ t ∈ Icc 0 T, |u₁ x t| ≤ B) ∧
      ∀ t ∈ Ioo 0 T, ‖grad (fun y => u₁ y t) x‖ ≤ B)
    (hbd₂ : ∃ B, ∀ x, (∀ t ∈ Icc 0 T, |u₂ x t| ≤ B) ∧
      ∀ t ∈ Ioo 0 T, ‖grad (fun y => u₂ y t) x‖ ≤ B) :
    ∀ x, ∀ t ∈ Icc 0 T, u₁ x t = u₂ x t ∧ m₁ x t = m₂ x t := by
  refine isMFGClassicalSolution_unique_of_timeDerivLocallyIntegrable F G m₀ hT C₀ hFb hGb hFL hGL
    hm₀ hFmono hGmono h₁ h₂ hbd₁ hbd₂ ?_ ?_ ?_ ?_
  all_goals cases d with
  | zero => first
      | exact timeDerivLocallyIntegrable_of_dim_zero hT h₁.1 (sol_continuousOn_deriv_u h₁)
      | exact timeDerivLocallyIntegrable_of_dim_zero hT h₂.1 (sol_continuousOn_deriv_u h₂)
      | exact timeDerivLocallyIntegrable_of_dim_zero hT h₁.2.1 (sol_continuousOn_deriv_m h₁)
      | exact timeDerivLocallyIntegrable_of_dim_zero hT h₂.2.1 (sol_continuousOn_deriv_m h₂)
  | succ n => first
      | exact timeDerivLocallyIntegrable_u_of_wanted h₁ hT C₀ hFb hFL hm₀ hbd₁
      | exact timeDerivLocallyIntegrable_u_of_wanted h₂ hT C₀ hFb hFL hm₀ hbd₂
      | exact timeDerivLocallyIntegrable_m_of_wanted h₁ hT C₀ hFb hFL hm₀ hbd₁
      | exact timeDerivLocallyIntegrable_m_of_wanted h₂ hT C₀ hFb hFL hm₀ hbd₂

end MathlibExt.GameTheory.MFGUniqueness
