/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KerrKUniform3D
public import MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

/-!
# Kerr Maxwell, increasing stability in `k`: the frozen statement (rung R0 of `kerr-k`)

`KerrStabThmKk` is Theorem K (`KerrStabThmK`) with every constant chosen **before** `∀ k`, and
with the stability bound made explicit in `k`:
`‖q − q′‖_{L²(Q)} ≤ C₁ (1 + k)²⁶ δ^{2/5} + C₂ (k + log 1/δ)⁻⁴`,
for every `k > 0` at distance at least `½` from the resonances (`KGap k`: `||n|² − k²| ≥ ½` for
all `n ∈ ℤ³`; this holds for `k² ∈ ℤ + ½`, `kGap_of_halfInt`, and on `k² ∈ [m − ½, m + ½]` for
each `m = 4^a(8b+7)`) and every `δ ≤ c₀ (1 + k)⁻²⁰`.

At fixed `δ` the right side is not monotone in `k`: it falls until `k* ≍ δ^{-1/75}`, which is
inside the allowed range, where it is `≍ δ^{4/75}` (Hölder), against `≍ (log 1/δ)⁻⁴` at fixed `k`
(`kerr-k/PLAN.md` §2, `kerr-k/LOSSES_V2.md`, edge checks E7, E9).
**Limit:** the constants are large (`C₂ ≈ √(1+36M²) (80π)⁴`), so the gain is asymptotic: it is
visible from `δ ≈ 10⁻³⁰⁰`, not at practical noise levels. Not proved here.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real

namespace MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellForward3D

/-- **Theorem K_k** (frozen, not proved here): increasing stability in `k` of the Kerr
coefficient `q` in `∇×∇×u − k²u + q|u|²u = 0`. For `0 < a < π/2` and `M > 0` there are constants
`C₁, C₂ > 0` and a radius `r₁ > 0`, all independent of `k`, such that for data and solution sizes
`ρ₀, r₀ ∈ (0, r₁]` there is `c₀ ∈ (0, 1)`, independent of `k`, with
`‖q − q′‖_{L²(Q)} ≤ C₁ (1 + k)²⁶ δ^{2/5} + C₂ (k + log 1/δ)⁻⁴`
for every `k > 0` with `KGap k` and every `δ > 0`
with `δ (1 + k)²⁰ ≤ c₀`, whenever the tangential-curl maps at `k` are `δ`-close. -/
def KerrStabThmKk : Prop :=
  ∀ a : ℝ, 0 < a → a < π / 2 → ∀ M : ℝ, 0 < M →
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧ ∃ r₁ : ℝ, 0 < r₁ ∧
      ∀ ρ₀ r₀ : ℝ, 0 < ρ₀ → 0 < r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
      ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧
        ∀ k : ℝ, 0 < k → KGap k →
        ∀ q q' : R3 → ℝ, KClass a M q → KClass a M q' →
        ∀ δ : ℝ, 0 < δ → δ * (1 + k) ^ 20 ≤ c₀ → KDataClose k ρ₀ r₀ δ q q' →
          √(∫ x in cubeQ, (q x - q' x) ^ 2) ≤
            C₁ * (1 + k) ^ 26 * δ ^ (2 / 5 : ℝ) + C₂ * (k + Real.log (1 / δ)) ^ (-4 : ℝ)

end MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
