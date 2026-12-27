/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.QuasiTensorAssembly3D

/-!
# Tests for the per-frequency bound and the tensor stability theorem (rung R5)

Axiom guards for `freqT_bound`, `parseval_split6` and the frozen theorem `quasiTensorStabThmT`,
and a pin of the frozen statement.
-/

open Real
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorForward3D

/--
info: 'MathlibExt.Analysis.Scattering.QuasiTensorForward3D.freqT_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms freqT_bound

/--
info: 'MathlibExt.Analysis.Scattering.QuasiTensorForward3D.parseval_split6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms parseval_split6

/--
info: 'MathlibExt.Analysis.Scattering.QuasiTensorForward3D.quasiTensorStabThmT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quasiTensorStabThmT


/-- The frozen statement, unfolded. -/
example : QuasiTensorStabThmT ↔
    ∀ a : ℝ, 0 < a → a < π / 2 → ∀ M : ℝ, 0 < M →
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ ρ₀ r₀ : ℝ, 0 < ρ₀ → 0 < r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
      ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧ δ₀ < 1 ∧
        ∀ N : ℕ, ∀ P P' : TCoeff (N + 1), TClass a M (N + 1) P → TClass a M (N + 1) P' →
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → TNeumannClose ρ₀ r₀ δ P P' →
          a1L2Diff P P' ≤ C * Real.log (1 / δ) ^ (-3 : ℝ) := Iff.rfl
