/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuadGradUnique3D

/-! Tests for F5: axiom guards and the corollary applied to the zero pair. -/

@[expose] public section

open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D

/-- info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.abs_le_of_xNormLe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms abs_le_of_xNormLe

/-- info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.abs_pd_le_of_xNormLe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms abs_pd_le_of_xNormLe

/-- info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.poincare_cube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms poincare_cube

/-- info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.isSmallSol_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms isSmallSol_unique

/-- info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.existsUnique_smallSol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms existsUnique_smallSol

/-- info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.quadGradStab_neumannClose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms quadGradStab_neumannClose

/-- The explicit threshold really satisfies the uniqueness condition. -/
example (M : ℝ) : CW * |M| * (uniqRad M + uniqRad M) * (3 + 11 * Real.pi ^ 2) < 1 :=
  small_of_le_uniqRad le_rfl le_rfl

/-- The statement shape of the corollary (frozen-style, Neumann-map form). -/
example : ∀ a : ℝ, 0 < a → a < Real.pi / 2 → ∀ M : ℝ, 0 < M → ∀ ρ₀ r₀ : ℝ, 0 < ρ₀ → 0 < r₀ →
    ρ₀ ≤ uniqRad M → r₀ ≤ uniqRad M →
    ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧ δ₀ < 1 ∧
      ∀ P₁ P₂ : QGCoeff, QGClass a M P₁ → QGClass a M P₂ →
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → QGNeumannClose ρ₀ r₀ δ P₁ P₂ →
        coeffL2Diff P₁ P₂ ≤ C * Real.log (1 / δ) ^ (-2 : ℝ) :=
  quadGradStab_neumannClose

