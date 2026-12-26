/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.Chi3MaxwellNonVacuity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.Chi3MaxwellNonVacuity3D`

Axiom guard for the non-vacuity example (rung R6 of the χ⁽³⁾ line), and a check that it uses
R0's frozen `TClass` and `TDataClose` with `χ ≠ χ′`.
-/

open Set Real
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
open MathlibExt.Analysis.Scattering.Chi3MaxwellStability3D

/--
info: 'MathlibExt.Analysis.Scattering.Chi3MaxwellStability3D.chi3NonVacuousT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chi3NonVacuousT

example {a M k r₁ : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (hM : 0 < M) (hk : 0 < k)
    (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) (hr₁ : 0 < r₁) :
    ∃ ρ₀ r₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ r₁ ∧ 0 < r₀ ∧ r₀ ≤ r₁ ∧
      ∀ δ : ℝ, 0 < δ → ∃ χ χ' : Tens4, TClass a M χ ∧ TClass a M χ' ∧ χ ≠ χ' ∧
        TDataClose k ρ₀ r₀ δ χ χ' :=
  chi3NonVacuousT a ha ha2 M hM k hk hk2 r₁ hr₁
