/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.KerrKStatement3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.KerrKStatement3D`

The frozen statement of rung R0 of `kerr-k`: it elaborates, uses no axioms, and for a fixed `k`
specialises to the shape of Theorem K with the extra Hölder term.
-/

open MeasureTheory Set Real
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
open MathlibExt.Analysis.Scattering.KerrMaxwellForward3D

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.KerrStabThmKk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms KerrStabThmKk

/-- The constants are fixed before `k`: one `c₀` serves every admissible `k`, here `k² = 1/2`
and `k² = 7` (in the gap interval around `7`, which is not a sum of three squares). -/
example (h : KerrStabThmKk) {a M : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (hM : 0 < M) :
    ∃ C₁ C₂ r₁ : ℝ, 0 < r₁ ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ k : ℝ, 0 < k → KGap k → ∀ q q' : R3 → ℝ, KClass a M q → KClass a M q' →
        ∀ δ : ℝ, 0 < δ → δ * (1 + k) ^ 20 ≤ c₀ → KDataClose k r₁ r₁ δ q q' →
          √(∫ x in cubeQ, (q x - q' x) ^ 2) ≤
            C₁ * (1 + k) ^ 26 * δ ^ (2 / 5 : ℝ) + C₂ * (k + Real.log (1 / δ)) ^ (-4 : ℝ) := by
  obtain ⟨C₁, -, C₂, -, r₁, hr₁, H⟩ := h a ha ha2 M hM
  obtain ⟨c₀, hc₀, -, H'⟩ := H r₁ r₁ hr₁ hr₁ le_rfl le_rfl
  exact ⟨C₁, C₂, r₁, hr₁, c₀, hc₀, H'⟩
