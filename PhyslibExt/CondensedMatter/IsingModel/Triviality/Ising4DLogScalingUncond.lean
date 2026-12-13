/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingBoxAGThirdTerm

/-!
# Unconditional Logarithmic Susceptibility Scaling for the 4D Ising Model

`IsingBoxAizenmanGrahamProof` derives the 4D logarithmic susceptibility bounds from the box
hypothesis `BoxAizenmanGrahamT 4 β₀ C`, and `IsingBoxAGThirdTerm` proves that hypothesis with
`C = 2d β_c(d)` (`boxAizenmanGrahamT_proved`). This file composes the two, so the statements
below carry no hypothesis beyond the range of `β`.

## Main results

* `boxAizenmanGrahamT_four`: `BoxAizenmanGrahamT 4 β₀ (2 · 4 · β_c(4))` for every `β₀ ≥ 0`.
* `isingAGIntegrated_four_uncond`: the integrated Aizenman–Graham inequality
  `IsingAGIntegrated 4 β₁ (4 / max 1 (8 β_c(4)))` on some `[β₁, β_c(4))`, `β₁ ≥ β₀`.
* `ising4dSusc_two_sided_log_uncond`: for each `0 < β₀ < β_c(4)` there is `β₁ ∈ [β₀, β_c(4))`
  such that on `[β₁, β_c(4))`, with `δ = β_c(4) - β`,
  `1 / (8 δ) ≤ χ(β) ≤ (2 / (c δ)) (A₁ + K₁ log (2 K₁ / (c δ)))`, explicit `c, A₁, K₁`.
* `ising4dSusc_log_window_uncond`: the same window with the constants packed into an
  existential: `∃ β₁ < β_c(4), ∃ c > 0, ∃ A K ≥ 0, ...`.
* `ising4dSusc_log_ratio_tendsto_one_uncond`:
  `log χ(β) / log (1 / (β_c(4) - β)) → 1` as `β ↑ β_c(4)`.

## References

* M. Aizenman, R. Graham, *On the renormalized coupling constant and the susceptibility in
  φ⁴₄ field theory and the Ising model in four dimensions*, Nucl. Phys. B 225 (1983).
* M. Aizenman, R. Fernández, *On the critical behavior of the magnetization in
  high-dimensional Ising models*, J. Stat. Phys. 44 (1986), §5.2.
-/

@[expose] public section

open Filter Topology Set

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

section Ising4DLogScalingUncond

/-- The box Aizenman–Graham hypothesis in `d = 4`, with `C = 2 · 4 · β_c(4)`. -/
theorem boxAizenmanGrahamT_four {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) :
    BoxAizenmanGrahamT 4 β₀ (2 * (4 : ℕ) * Ising.betaC 4) :=
  boxAizenmanGrahamT_proved (by norm_num) hβ₀

/-- The constant `C = 2 · 4 · β_c(4)` is nonnegative. -/
lemma i4u_C_nonneg : (0 : ℝ) ≤ 2 * (4 : ℕ) * Ising.betaC 4 :=
  mul_nonneg (by positivity) (isr_betaC_pos (d := 4) (by norm_num)).le

/-- **Integrated 4D Aizenman–Graham inequality, unconditionally.** -/
theorem isingAGIntegrated_four_uncond {β₀ : ℝ} (hβ₀ : 0 < β₀) (hlt : β₀ < Ising.betaC 4) :
    ∃ β₁, β₀ ≤ β₁ ∧ β₁ < Ising.betaC 4 ∧
      IsingAGIntegrated 4 β₁ (4 / max 1 (2 * (4 : ℕ) * Ising.betaC 4)) :=
  isingAGIntegrated_four_of_boxT hβ₀ hlt i4u_C_nonneg (boxAizenmanGrahamT_four hβ₀.le)

/-- **4D two-sided logarithmic susceptibility window, unconditionally.** For `0 < β₀ < β_c(4)`
there is `β₁ ∈ [β₀, β_c(4))` such that for `β ∈ [β₁, β_c(4))`, with `δ = β_c(4) - β` and
`c = 4 / max 1 (8 β_c(4))`,
`1 / (8 δ) ≤ χ(β) ≤ (2 / (c δ)) (1 + A + K log (2 K / (c δ)))`, where
`A = (27/8) β₁⁻² (log (1 + 4 β_c(4)) + log (3 · 33⁴))` and `K = (27/2) β₁⁻²`. -/
theorem ising4dSusc_two_sided_log_uncond {β₀ : ℝ} (hβ₀ : 0 < β₀) (hlt : β₀ < Ising.betaC 4) :
    ∃ β₁, β₀ ≤ β₁ ∧ β₁ < Ising.betaC 4 ∧ ∀ β ∈ Ico β₁ (Ising.betaC 4),
      1 / (8 * (Ising.betaC 4 - β)) ≤ isingSusc 4 β ∧
        isingSusc 4 β ≤
          2 / ((4 / max 1 (2 * (4 : ℕ) * Ising.betaC 4)) * (Ising.betaC 4 - β)) *
            (1 + (27 / 8) / β₁ ^ 2 *
                (Real.log (1 + 4 * Ising.betaC 4) + Real.log (3 * 33 ^ 4)) +
              (27 / 2) / β₁ ^ 2 *
                Real.log (2 * ((27 / 2) / β₁ ^ 2) /
                  ((4 / max 1 (2 * (4 : ℕ) * Ising.betaC 4)) * (Ising.betaC 4 - β)))) :=
  ising4dSusc_two_sided_log_of_boxT hβ₀ hlt i4u_C_nonneg (boxAizenmanGrahamT_four hβ₀.le)

/-- **4D logarithmic susceptibility window, unconditionally, constants packed.** There are
`β₁ ∈ (0, β_c(4))`, `c > 0` and `A, K ≥ 0` such that for every `β ∈ [β₁, β_c(4))`, with
`δ = β_c(4) - β`, `1 / (8 δ) ≤ χ(β) ≤ (2 / (c δ)) (A + K log (2 K / (c δ)))`. -/
theorem ising4dSusc_log_window_uncond :
    ∃ β₁ c A K : ℝ, 0 < β₁ ∧ β₁ < Ising.betaC 4 ∧ 0 < c ∧ 0 ≤ A ∧ 0 ≤ K ∧
      ∀ β ∈ Ico β₁ (Ising.betaC 4),
        1 / (8 * (Ising.betaC 4 - β)) ≤ isingSusc 4 β ∧
          isingSusc 4 β ≤ 2 / (c * (Ising.betaC 4 - β)) *
            (A + K * Real.log (2 * K / (c * (Ising.betaC 4 - β)))) := by
  have hβc := isr_betaC_pos (d := 4) (by norm_num)
  obtain ⟨β₁, h01, h1lt, hwin⟩ :=
    ising4dSusc_two_sided_log_uncond (β₀ := Ising.betaC 4 / 2) (by positivity) (by linarith)
  have hβ₁ : 0 < β₁ := lt_of_lt_of_le (by positivity) h01
  refine ⟨β₁, 4 / max 1 (2 * (4 : ℕ) * Ising.betaC 4),
    1 + (27 / 8) / β₁ ^ 2 * (Real.log (1 + 4 * Ising.betaC 4) + Real.log (3 * 33 ^ 4)),
    (27 / 2) / β₁ ^ 2, hβ₁, h1lt,
    div_pos (by norm_num) (lt_of_lt_of_le one_pos (le_max_left _ _)), ?_, by positivity,
    hwin⟩
  have h1 : 0 ≤ Real.log (1 + 4 * Ising.betaC 4) := Real.log_nonneg (by linarith)
  have h2 : 0 ≤ Real.log (3 * 33 ^ 4 : ℝ) := Real.log_nonneg (by norm_num)
  positivity

/-- **4D exponent `γ = 1` up to logarithms, unconditionally:**
`log χ(β) / log (1 / (β_c(4) - β)) → 1` as `β ↑ β_c(4)`. -/
theorem ising4dSusc_log_ratio_tendsto_one_uncond :
    Tendsto (fun β => Real.log (isingSusc 4 β) / Real.log (1 / (Ising.betaC 4 - β)))
      (𝓝[<] Ising.betaC 4) (𝓝 1) := by
  have hβc := isr_betaC_pos (d := 4) (by norm_num)
  exact ising4dSusc_log_ratio_tendsto_one_of_boxT (beta0 := Ising.betaC 4 / 2)
    (by positivity) (by linarith) i4u_C_nonneg (boxAizenmanGrahamT_four (by positivity))

end Ising4DLogScalingUncond

end Triviality
end Ising
end StatMech
