/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.QuadGradNonvac3D

/-!
# Tests for review fix F1: the data hypothesis of `QuadGradStabThmQ` can be met
-/

open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open Set Real

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.pdW_eq_zero_of_harmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pdW_eq_zero_of_harmonic

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.qgDataClose_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms qgDataClose_zero


/-- Every hypothesis of the frozen theorem holds at once for `P₁ = P₂ = 0` and every `δ`:
the theorem is not vacuous (non-vacuity of the data hypothesis is shown only for this pair). -/
example (a M ρ₀ r₀ δ : ℝ) :
    QGClass a M zeroCoeff ∧ QGClass a M zeroCoeff ∧ QGDataClose ρ₀ r₀ δ zeroCoeff zeroCoeff :=
  ⟨qgClass_zero a M, qgClass_zero a M, qgDataClose_zero ρ₀ r₀ δ⟩

/-- So the frozen theorem's conclusion can be reached through its hypotheses (here it reads
`coeffL2Diff 0 0 ≤ C log(1/δ)⁻²`). -/
example (a : ℝ) (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) (hM : 0 < M) (ρ₀ r₀ : ℝ) (hρ₀ : 0 < ρ₀)
    (hr₀ : 0 < r₀) : ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧ δ₀ < 1 ∧
      coeffL2Diff zeroCoeff zeroCoeff ≤ C * Real.log (1 / δ₀) ^ (-2 : ℝ) := by
  obtain ⟨C, δ₀, hC, hδ₀, hδ₁, h⟩ := quadGradStabThmQ a ha ha2 M hM ρ₀ r₀ hρ₀ hr₀
  exact ⟨C, δ₀, hC, hδ₀, hδ₁, h _ _ (qgClass_zero a M) (qgClass_zero a M) δ₀ hδ₀ le_rfl
    (qgDataClose_zero ρ₀ r₀ δ₀)⟩
