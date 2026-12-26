/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.Chi3MaxwellUnique3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.Chi3MaxwellUnique3D`

Axiom guards for uniqueness of small solutions (rung R2 of the χ⁽³⁾ line) and its statements
against R0's frozen `IsSmallSolT` and `TDataClose`.
-/

open Set Real
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
open MathlibExt.Analysis.Scattering.Chi3MaxwellStability3D
open MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D

/--
info: 'MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D.phiC_coefK_of_sol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phiC_coefK_of_sol

/--
info: 'MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D.eqOn_of_isSmallSolC_rep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eqOn_of_isSmallSolC_rep

/--
info: 'MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D.isSmallSolC_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isSmallSolC_unique

/--
info: 'MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D.existsUnique_smallSolC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms existsUnique_smallSolC

/--
info: 'MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D.cDataClose_of_neumannClose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cDataClose_of_neumannClose

example : MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D.uniqRadC = fun k M Cd cχ =>
    1 / (9 * (Cd + cχ + 1) *
      (MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.ck k *
        (16 * MathlibExt.Analysis.Scattering.QuadGradForward3D.CW * |M|) * cχ + 1)) := rfl

/-- Uniqueness in the frozen statement's terms. -/
example {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {k : ℝ} (hk : 0 < k)
    (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ ρ₀ r₀ δ : ℝ, 0 ≤ ρ₀ → 0 ≤ r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
      ∀ χ χ' : Tens4, TClass a M χ → TClass a M χ' → TDataClose k ρ₀ r₀ δ χ χ' →
      ∀ v : VF, IsMaxData k v → C4LeV v ρ₀ → ∀ u u' : VF, IsSmallSolT χ k r₀ v u →
        IsSmallSolT χ' k r₀ v u' → tanCurlSq (fun x => u x - u' x) ≤ δ ^ 2 :=
  cDataClose_of_neumannClose ha ha2 M hk hk2
