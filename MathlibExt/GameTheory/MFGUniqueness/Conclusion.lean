/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.GameTheory.MFGUniqueness.TimeIdentity

/-!
# Uniqueness for the MFG system from the named regularity hypothesis
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open MathlibExt.Probability.FokkerPlanck MathlibExt.GameTheory.MeanFieldGameSystem

namespace MathlibExt.GameTheory.MFGUniqueness

variable {d : ℕ}
variable {F G : (Fin d → ℝ) → ProbabilityMeasure (Fin d → ℝ) → ℝ} {m₀ : (Fin d → ℝ) → ℝ} {T : ℝ}

/-- Densities of a classical solution: integrable, total mass `1`, and integrals against `μ t`
are integrals against `m(·, t) dx`. -/
theorem sol_density {u m : (Fin d → ℝ) → ℝ → ℝ} {μ : ℝ → ProbabilityMeasure (Fin d → ℝ)}
    (h : IsMFGClassicalSolution F G m₀ T u m μ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (fun x => m x t) ∧ ∫ x, m x t = 1 ∧
      ∀ g : (Fin d → ℝ) → ℝ, ∫ x, g x ∂(μ t : Measure (Fin d → ℝ)) = ∫ x, m x t * g x := by
  obtain ⟨hnn, hμ, -⟩ := h.2.2.2.2.1 t ht
  have hc : Continuous fun x => m x t := continuous_of_continuousOn_prod h.2.1 ht
  have hmeas : Measurable fun x => ENNReal.ofReal (m x t) :=
    ENNReal.measurable_ofReal.comp hc.measurable
  have hlin : ∫⁻ x, ENNReal.ofReal (m x t) = 1 := by
    have := congrArg (fun ν : Measure (Fin d → ℝ) => ν univ) hμ
    simp only [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
    exact this.symm
  have hint : Integrable (fun x => m x t) := by
    refine ⟨hc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn), hlin]
    exact ENNReal.one_lt_top
  refine ⟨hint, ?_, ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hc.aestronglyMeasurable,
      hlin, ENNReal.toReal_one]
  · intro g
    rw [hμ, integral_withDensity_eq_integral_toReal_smul hmeas
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top) g]
    simp_rw [ENNReal.toReal_ofReal (hnn _), smul_eq_mul]


/-- The cutoff error term of `energyRHS` for the coordinate `i`. -/
noncomputable def errTerm (χ U1 U2 M1 M2 : (Fin d → ℝ) → ℝ) (i : Fin d) (x : Fin d → ℝ) : ℝ :=
  (M1 x - M2 x) * (2 * pderiv i χ x * (pderiv i U1 x - pderiv i U2 x) +
    pderiv i (pderiv i χ) x * (U1 x - U2 x)) -
  pderiv i χ x * (U1 x - U2 x) * (pderiv i U1 x * M1 x - pderiv i U2 x * M2 x)

theorem energyRHS_eq (χ U1 U2 M1 M2 F1 F2 : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    energyRHS χ U1 U2 M1 M2 F1 F2 x =
      -(χ x * ((M1 x - M2 x) * (F1 x - F2 x))) -
        χ x * ∑ i, (M1 x + M2 x) / 2 * (pderiv i U1 x - pderiv i U2 x) ^ 2 +
        ∑ i, errTerm χ U1 U2 M1 M2 i x := by
  rw [energyRHS, Finset.mul_sum]
  rw [Finset.sum_congr rfl (g := fun i => -(χ x * ((M1 x + M2 x) / 2 *
      (pderiv i U1 x - pderiv i U2 x) ^ 2)) + errTerm χ U1 U2 M1 M2 i x)
    (fun i _ => by rw [errTerm]; ring), Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

theorem abs_errTerm_le {n w dw al be a b M1 M2 α β B : ℝ} (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hn : n = M1 - M2) (hw : |w| ≤ 2 * B) (hdw : |dw| ≤ 2 * B) (ha : |a| ≤ B) (hb : |b| ≤ B)
    (hal : |al| ≤ α) (hbe : |be| ≤ β) :
    |n * (2 * al * dw + be * w) - al * w * (a * M1 - b * M2)| ≤
      (M1 + M2) * (4 * α * B + 2 * β * B + 2 * α * B ^ 2) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) ha
  have hα : 0 ≤ α := le_trans (abs_nonneg _) hal
  have hβ : 0 ≤ β := le_trans (abs_nonneg _) hbe
  have hn' : |n| ≤ M1 + M2 := by
    rw [hn, abs_le]; constructor <;> linarith
  have h1 : |2 * al * dw + be * w| ≤ 4 * α * B + 2 * β * B := by
    calc |2 * al * dw + be * w| ≤ |2 * al * dw| + |be * w| := abs_add_le _ _
      _ = 2 * |al| * |dw| + |be| * |w| := by rw [abs_mul, abs_mul, abs_mul, abs_two]
      _ ≤ 2 * α * (2 * B) + β * (2 * B) := by gcongr
      _ = 4 * α * B + 2 * β * B := by ring
  have h2 : |a * M1 - b * M2| ≤ B * (M1 + M2) := by
    calc |a * M1 - b * M2| ≤ |a * M1| + |b * M2| := abs_sub _ _
      _ = |a| * M1 + |b| * M2 := by rw [abs_mul, abs_mul, abs_of_nonneg hM1, abs_of_nonneg hM2]
      _ ≤ B * M1 + B * M2 := by gcongr
      _ = B * (M1 + M2) := by ring
  calc |n * (2 * al * dw + be * w) - al * w * (a * M1 - b * M2)|
      ≤ |n * (2 * al * dw + be * w)| + |al * w * (a * M1 - b * M2)| := abs_sub _ _
    _ = |n| * |2 * al * dw + be * w| + |al| * |w| * |a * M1 - b * M2| := by
        rw [abs_mul, abs_mul, abs_mul]
    _ ≤ (M1 + M2) * (4 * α * B + 2 * β * B) + α * (2 * B) * (B * (M1 + M2)) := by
        gcongr
    _ = (M1 + M2) * (4 * α * B + 2 * β * B + 2 * α * B ^ 2) := by ring

end MathlibExt.GameTheory.MFGUniqueness
