/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.KerrMaxwellNonVacuity3D

/-!
# Tests for the Kerr–Maxwell non-vacuity rung (R6)

Axiom guards for the headline results of `KerrMaxwellNonVacuity3D`, and a statement twin of
`kerrNonVacuousK` written from the R0 review (kerr/r0/REVIEW_R0.md §4), with the frozen
`KClass` and `KDataClose` of `KerrMaxwellStability3D`.
-/

open Set Real
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
open MathlibExt.Analysis.Scattering.KerrMaxwellForward3D

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.kerrNonVacuousK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kerrNonVacuousK

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.tanCurlSq_neg_wfunK_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tanCurlSq_neg_wfunK_le

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.kClass_const_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kClass_const_mul

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.exists_isSmallSolK_wfunK_of_rep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_isSmallSolK_wfunK_of_rep

/-- Statement twin (REVIEW_R0.md §4): for every `r₁ > 0` there are `ρ₀, r₀ ∈ (0, r₁]` such
that for every `δ > 0` a pair `q ≠ q′` in `𝒦(a, M)` meets the data hypothesis. -/
example : ∀ a : ℝ, 0 < a → a < π / 2 → ∀ M : ℝ, 0 < M → ∀ k : ℝ, 0 < k →
    (∃ m : ℤ, k ^ 2 = m + 1 / 2) →
    ∀ r₁ : ℝ, 0 < r₁ → ∃ ρ₀ r₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ r₁ ∧ 0 < r₀ ∧ r₀ ≤ r₁ ∧
      ∀ δ : ℝ, 0 < δ → ∃ q q' : R3 → ℝ, KClass a M q ∧ KClass a M q' ∧ q ≠ q' ∧
        KDataClose k ρ₀ r₀ δ q q' :=
  kerrNonVacuousK
