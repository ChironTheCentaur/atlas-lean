/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SHGMaxwellNonVacuity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.SHGMaxwellNonVacuity3D`

Axiom guards for rung R6 of the SHG line, the `rfl` twin of `SHGNonVacuousS`, and the statement
restated in full.
-/

open MeasureTheory Set Real
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
open MathlibExt.Analysis.Scattering.KerrMaxwellForward3D
open MathlibExt.Analysis.Scattering.SHGMaxwellStability3D
open MathlibExt.Analysis.Scattering.SHGForward3D

/--
info: 'MathlibExt.Analysis.Scattering.SHGForward3D.exists_isSmallSolS_wfunK_of_rep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_isSmallSolS_wfunK_of_rep

/--
info: 'MathlibExt.Analysis.Scattering.SHGForward3D.sClass_const_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sClass_const_mul

/--
info: 'MathlibExt.Analysis.Scattering.SHGForward3D.sClass_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sClass_mono

/--
info: 'MathlibExt.Analysis.Scattering.SHGForward3D.shgNonVacuousS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms shgNonVacuousS


/-- `rfl` twin of the non-vacuity property (strong form: every `ρ₀, r₀, δ > 0`). -/
example : SHGNonVacuousS = ∀ a : ℝ, 0 < a → a < π / 2 → ∀ M : ℝ, 0 < M → ∀ k : ℝ, 0 < k →
    (∃ m : ℤ, 8 * k ^ 2 = 2 * m + 1) →
    ∀ ρ₀ r₀ δ : ℝ, 0 < ρ₀ → 0 < r₀ → 0 < δ →
      ∃ χ χo χ' χo' : Tens, SClass a M χ ∧ SClass a M χo ∧ SClass a M χ' ∧ SClass a M χo' ∧
        χ ≠ χ' ∧ SDataClose k ρ₀ r₀ δ χ χo χ' χo' := rfl

/-- The statement, restated in full and discharged: Theorem S's data hypothesis holds for a pair
with `χ ≠ χ′`, at every data size, solution size and `δ`. -/
example : ∀ a : ℝ, 0 < a → a < π / 2 → ∀ M : ℝ, 0 < M → ∀ k : ℝ, 0 < k →
    (∃ m : ℤ, 8 * k ^ 2 = 2 * m + 1) →
    ∀ ρ₀ r₀ δ : ℝ, 0 < ρ₀ → 0 < r₀ → 0 < δ →
      ∃ χ χo χ' χo' : Tens, SClass a M χ ∧ SClass a M χo ∧ SClass a M χ' ∧ SClass a M χo' ∧
        χ ≠ χ' ∧ SDataClose k ρ₀ r₀ δ χ χo χ' χo' :=
  shgNonVacuousS

/-- The hypotheses of the frozen statement are met: in `SHGStabThmS`, with any `ρ₀, r₀ ∈ (0, r₁]`
and any `δ ∈ (0, δ₀]`, the premise list is satisfiable with `χ ≠ χ′`. -/
example (a : ℝ) (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) (hM : 0 < M) (k : ℝ) (hk : 0 < k)
    (hk8 : ∃ m : ℤ, 8 * k ^ 2 = 2 * m + 1) (ρ₀ r₀ δ : ℝ) (hρ : 0 < ρ₀) (hr : 0 < r₀)
    (hδ : 0 < δ) :
    ∃ χ χo χ' χo' : Tens, SClass a M χ ∧ SClass a M χo ∧ SClass a M χ' ∧ SClass a M χo' ∧
      χ ≠ χ' ∧ SDataClose k ρ₀ r₀ δ χ χo χ' χo' :=
  shgNonVacuousS a ha ha2 M hM k hk hk8 ρ₀ r₀ δ hρ hr hδ
