/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuadGradWitness3D

/-! Tests for F6: axiom guards, and the witness meeting the corollary's hypotheses. -/

@[expose] public section

open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D

/-- info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.exists_ne_neumannClose' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_ne_neumannClose

/-- info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.neumannClose_self' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms neumannClose_self

/-- info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.exists_isSmallSol_C3_bound_unif'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_isSmallSol_C3_bound_unif

/-- Every hypothesis of `quadGradStab_neumannClose` at once, with `P₁ ≠ P₂`, for any `δ > 0`:
the explicit choice `ρ₀ = r₀ = min ρ₁ (uniqRad M)`. -/
example {a : ℝ} (ha : 0 < a) (ha2 : a < Real.pi / 2) {M : ℝ} (hM : 0 < M) :
    ∃ ρ₀ r₀ : ℝ, 0 < ρ₀ ∧ 0 < r₀ ∧ ρ₀ ≤ uniqRad M ∧ r₀ ≤ uniqRad M ∧
      ∀ δ : ℝ, 0 < δ → ∃ P₁ P₂ : QGCoeff, QGClass a M P₁ ∧ QGClass a M P₂ ∧ P₁ ≠ P₂ ∧
        QGNeumannClose ρ₀ r₀ δ P₁ P₂ := by
  set r₀ := uniqRad M
  obtain ⟨ρ₁, hρ₁, H⟩ := exists_ne_neumannClose ha ha2 hM (uniqRad_pos M) (le_refl r₀)
  have hρ : 0 < min ρ₁ r₀ := lt_min hρ₁ (uniqRad_pos M)
  refine ⟨min ρ₁ r₀, r₀, hρ, uniqRad_pos M, min_le_right _ _, le_rfl, fun δ hδ => ?_⟩
  obtain ⟨P₁, P₂, h₁, h₂, hne, hN, -⟩ :=
    (H (min ρ₁ r₀) hρ (min_le_left _ _) (min_le_right _ _)).2 δ hδ
  exact ⟨P₁, P₂, h₁, h₂, hne, hN⟩
