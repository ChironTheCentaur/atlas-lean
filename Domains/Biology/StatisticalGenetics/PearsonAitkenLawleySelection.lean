/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import MathlibExt.LinearAlgebra.Matrix.AitkenBlockIdentity
import Mathlib.Probability.Independence.Integration

/-!
# Pearson–Aitken–Lawley selection formulas

Selection that acts on a random vector `X` only, by reweighting the population with a density
`w(X)`, changes the law of `X` but not the regression of `Y` on `X`. When `Y = a + B X + E`
with a residual `E` independent of `X`, the residual keeps its law and its independence of
`X` under the selected measure `ν = w(X) · μ`.

## Main result

* `indepFun_and_map_residual_selected`: if `X` and `E` are independent under a probability
  measure `μ` and `∫⁻ ω, w (X ω) ∂μ = 1`, then under `selectedMeasure μ X w` the residual `E`
  remains independent of `X` and has the same law as under `μ`.

Sources: A. C. Aitken, "Note on selection from a multivariate normal population", Proc.
Edinburgh Math. Soc. (2) 4 (1934) 106–110, p. 108; D. N. Lawley, "A note on Karl Pearson's
selection formulae", Proc. R. Soc. Edinburgh A 62 (1943) 28–30.
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.PearsonAitkenLawleySelectionWanted

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}

/-- The selected population: `μ` reweighted by the selection density `w`, evaluated at the
selected-on vector `X`. -/
noncomputable def selectedMeasure (μ : Measure Ω) (X : Ω → Fin p → ℝ)
    (w : (Fin p → ℝ) → ℝ≥0∞) : Measure Ω :=
  μ.withDensity fun ω => w (X ω)

/-- The response vector `Y = a + B X + E` of the linear regression model. -/
def response (a : Fin q → ℝ) (B : Matrix (Fin q) (Fin p) ℝ) (X : Ω → Fin p → ℝ)
    (E : Ω → Fin q → ℝ) (ω : Ω) : Fin q → ℝ :=
  a + B *ᵥ X ω + E ω

/-- **Selection on `X` preserves the residual** (Lawley 1943; Aitken 1934, p. 108). Let `μ` be a
probability measure on `Ω`, let `X : Ω → ℝ^p` and `E : Ω → ℝ^q` be measurable and independent
under `μ`, and let the selection density `w : ℝ^p → [0, ∞]` be measurable with
`∫⁻ w(X) dμ = 1`. Then under the selected measure `ν = w(X) · μ` the residual `E` is still
independent of `X`, and its law under `ν` equals its law under `μ`.

Source: Lawley (1943); Aitken (1934), p. 108. -/
public theorem indepFun_and_map_residual_selected (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Fin p → ℝ) (E : Ω → Fin q → ℝ) (w : (Fin p → ℝ) → ℝ≥0∞)
    (hX : Measurable X) (hE : Measurable E) (hw : Measurable w) (hind : IndepFun X E μ)
    (hnorm : ∫⁻ ω, w (X ω) ∂μ = 1) :
    IndepFun X E (selectedMeasure μ X w) ∧ (selectedMeasure μ X w).map E = μ.map E := by
  have hfactor : ∀ {s : Set (Fin p → ℝ)} {t : Set (Fin q → ℝ)},
      MeasurableSet s → MeasurableSet t →
      selectedMeasure μ X w (X ⁻¹' s ∩ E ⁻¹' t) =
        selectedMeasure μ X w (X ⁻¹' s) * μ (E ⁻¹' t) := by
    intro s t hs ht
    rw [selectedMeasure, withDensity_apply _ ((hX hs).inter (hE ht)),
      withDensity_apply _ (hX hs)]
    let f : Ω → ℝ≥0∞ := (s.indicator w) ∘ X
    let g : Ω → ℝ≥0∞ := (t.indicator (fun _ => (1 : ℝ≥0∞))) ∘ E
    have hf : Measurable f := (hw.indicator hs).comp hX
    have hg : Measurable g := (measurable_const.indicator ht).comp hE
    have hfg : IndepFun f g μ := hind.comp (hw.indicator hs) (measurable_const.indicator ht)
    have hmul : ∫⁻ ω in X ⁻¹' s ∩ E ⁻¹' t, w (X ω) ∂μ = ∫⁻ ω, (f * g) ω ∂μ := by
      rw [← lintegral_indicator ((hX hs).inter (hE ht))]
      refine lintegral_congr fun ω => ?_
      by_cases h1 : X ω ∈ s <;> by_cases h2 : E ω ∈ t <;>
        simp [f, g, Pi.mul_apply, Set.indicator, h1, h2]
    have hf_int : ∫⁻ ω, f ω ∂μ = ∫⁻ ω in X ⁻¹' s, w (X ω) ∂μ := by
      rw [← lintegral_indicator (hX hs)]
      refine lintegral_congr fun ω => ?_
      by_cases h1 : X ω ∈ s <;> simp [f, Set.indicator, h1]
    have hg_int : ∫⁻ ω, g ω ∂μ = μ (E ⁻¹' t) := by
      have hge : g = (E ⁻¹' t).indicator (1 : Ω → ℝ≥0∞) := by
        ext ω
        by_cases h2 : E ω ∈ t <;> simp [g, Set.indicator, h2]
      rw [hge, lintegral_indicator_one (hE ht)]
    rw [hmul, lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hf hg hfg, hf_int, hg_int]
  have hE_eq : ∀ {t : Set (Fin q → ℝ)}, MeasurableSet t →
      selectedMeasure μ X w (E ⁻¹' t) = μ (E ⁻¹' t) := by
    intro t ht
    have h := hfactor MeasurableSet.univ ht
    have huniv : selectedMeasure μ X w Set.univ = 1 := by
      rw [selectedMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hnorm]
    simpa [Set.preimage_univ, Set.univ_inter, huniv] using h
  refine ⟨indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s t hs ht => ?_, ?_⟩
  · rw [hfactor hs ht, hE_eq ht]
  · ext t ht
    rw [Measure.map_apply hE ht, Measure.map_apply hE ht, hE_eq ht]

end WantedExt.Biology.StatisticalGenetics.PearsonAitkenLawleySelectionWanted
