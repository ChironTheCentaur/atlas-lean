/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MFGUniqueness.Unconditional

/-!
# Tests for Lasry–Lions uniqueness of classical MFG solutions

* the theorem applies in every dimension, here in the form "the value functions agree at every
  time in `[0, T]`";
* in the one-state dimension `d = 0`, every classical solution with bounded `u` of the system
  with `F = G = 0`, `m₀ = 1` on `[0, 1]` is the explicit one `u = 0`, `m = 1`.
-/

@[expose] public section

open MeasureTheory Set MathlibExt.Probability.FokkerPlanck
  MathlibExt.GameTheory.MeanFieldGameSystem MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace MathlibExtTest.GameTheory.MeanFieldGameSystemUniqueness

/-- The theorem in the form "equal value functions and densities at each time". -/
example {d : ℕ} (F G : (Fin d → ℝ) → ProbabilityMeasure (Fin d → ℝ) → ℝ) (m₀ : (Fin d → ℝ) → ℝ)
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
    ∀ t ∈ Icc 0 T, (fun x => u₁ x t) = (fun x => u₂ x t) ∧
      (fun x => m₁ x t) = (fun x => m₂ x t) := by
  intro t ht
  have h := isMFGClassicalSolution_unique F G m₀ hT C₀ hFb hGb hFL hGL hm₀ hFmono hGmono
    h₁ h₂ hbd₁ hbd₂
  exact ⟨funext fun x => (h x t ht).1, funext fun x => (h x t ht).2⟩

/-- The unique probability measure on the one-point space `ℝ⁰ = Fin 0 → ℝ`. -/
noncomputable def pt : ProbabilityMeasure (Fin 0 → ℝ) :=
  ⟨Measure.dirac 0, inferInstance⟩

lemma volume_eq_dirac : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac 0 := by
  rw [Measure.volume_pi_eq_dirac]
  congr 1
  exact Subsingleton.elim _ _

lemma integrable_norm_zero (f : (Fin 0 → ℝ) → ℝ) (hf : ∀ x, f x = 0) (μ : Measure (Fin 0 → ℝ)) :
    Integrable f μ := by
  have : f = fun _ => 0 := funext hf
  rw [this]
  exact integrable_zero _ _ _

/-- The explicit solution `u = 0`, `m = 1`. -/
lemma isSol_const : IsMFGClassicalSolution (d := 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ => 1) 1
    (fun _ _ => 0) (fun _ _ => 1) (fun _ => pt) := by
  refine ⟨continuousOn_const, continuousOn_const, fun _ _ => ⟨contDiff_const, contDiff_const⟩,
    fun _ => ⟨contDiffOn_const, contDiffOn_const⟩, fun _ _ => ⟨fun _ => zero_le_one, ?_, ?_⟩,
    fun _ _ x => ?_, fun _ _ x => ?_, fun _ => rfl, fun _ => rfl⟩
  · simp [pt, volume_eq_dirac]
  · exact integrable_norm_zero _ (fun x => by rw [Subsingleton.elim x 0, norm_zero]) _
  · simp [divergence]
  · simp [fokkerPlanckOp, divergence]

/-- Every classical solution with bounded `u` and `Du` of the one-state system with `F = G = 0`,
`m₀ = 1` on `[0, 1]` is `u = 0`, `m = 1`. -/
example {u m : (Fin 0 → ℝ) → ℝ → ℝ} {μ : ℝ → ProbabilityMeasure (Fin 0 → ℝ)}
    (h : IsMFGClassicalSolution (d := 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ => 1) 1 u m μ)
    (hbd : ∃ B, ∀ x, (∀ t ∈ Icc 0 1, |u x t| ≤ B) ∧
      ∀ t ∈ Ioo 0 1, ‖grad (fun y => u y t) x‖ ≤ B) :
    ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, u x t = 0 ∧ m x t = 1 := by
  have hsub : ∀ ν₁ ν₂ : ProbabilityMeasure (Fin 0 → ℝ), ν₁ = ν₂ := by
    intro ν₁ ν₂
    apply ProbabilityMeasure.toMeasure_injective
    ext s _
    rcases (Set.subsingleton_of_subsingleton (s := s)).eq_empty_or_singleton with hs | ⟨a, hs⟩
    · simp [hs]
    · have : s = univ := by
        rw [hs]
        exact eq_univ_of_forall fun y => Subsingleton.elim y a
      rw [this, measure_univ, measure_univ]
  refine isMFGClassicalSolution_unique (d := 0) _ _ _ one_pos 0 (fun _ _ _ => by simp)
    (fun _ _ _ => by simp) (fun _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ => by simp)
    ⟨fun _ => zero_le_one, by simp [volume_eq_dirac],
      ⟨1, ⟨one_pos, le_rfl⟩, 0, fun _ _ => by simp⟩,
      integrable_norm_zero _ (fun x => by rw [Subsingleton.elim x 0, norm_zero]; ring) _⟩
    (fun ν₁ ν₂ _ _ hne => absurd (hsub ν₁ ν₂) hne) (fun _ _ _ _ => by simp) h isSol_const hbd
    ⟨0, fun _ => ⟨fun _ _ => by simp, fun _ _ => by rw [Subsingleton.elim (grad _ _) 0, norm_zero]⟩⟩

end MathlibExtTest.GameTheory.MeanFieldGameSystemUniqueness
