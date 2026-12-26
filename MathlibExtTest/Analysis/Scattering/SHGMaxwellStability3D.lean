/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SHGMaxwellStability3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.SHGMaxwellStability3D`

Axiom guards for the non-vacuity results, and `rfl` twins freezing `SHGStabThmS` and every
definition it adds. Later rungs must prove exactly this statement. The Kerr R0 definitions it
reuses (`KClass`, `IsMaxData`, `C4LeV`, `W2PNormLe`, `tanCurlSq`, `curlW`) are frozen by the Kerr
R0 twins.
-/

open MeasureTheory Set Real
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
open MathlibExt.Analysis.Scattering.SHGMaxwellStability3D

/--
info: 'MathlibExt.Analysis.Scattering.SHGMaxwellStability3D.sClass_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sClass_zero

/--
info: 'MathlibExt.Analysis.Scattering.SHGMaxwellStability3D.exists_sClass_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_sClass_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.SHGMaxwellStability3D.isSmallSolS_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isSmallSolS_zero

/--
info: 'MathlibExt.Analysis.Scattering.SHGMaxwellStability3D.sDataClose_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sDataClose_zero

/--
info: 'MathlibExt.Analysis.Scattering.SHGMaxwellStability3D.exists_k_eightOdd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_k_eightOdd

/--
info: 'MathlibExt.Analysis.Scattering.SHGMaxwellStability3D.twoK_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoK_half

/-! ## Frozen statement (Theorem S) -/

example : SHGStabThmS =
    ∀ a : ℝ, 0 < a → a < π / 2 → ∀ M : ℝ, 0 < M → ∀ k : ℝ, 0 < k →
      (∃ m : ℤ, 8 * k ^ 2 = 2 * m + 1) →
      ∃ C : ℝ, 0 < C ∧ ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ ρ₀ r₀ : ℝ, 0 < ρ₀ → 0 < r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
        ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧
          ∀ χ χo χ' χo' : Tens, SClass a M χ → SClass a M χo → SClass a M χ' → SClass a M χo' →
          ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → SDataClose k ρ₀ r₀ δ χ χo χ' χo' →
            √(∫ x in cubeQ, ∑ i, ∑ j, ∑ l, (χ i j l x - χ' i j l x) ^ 2) ≤
              C * Real.log (1 / δ) ^ (-4 : ℝ) := rfl

example : Tens = (Fin 3 → Fin 3 → Fin 3 → R3 → ℝ) := rfl
example (a M : ℝ) (χ : Tens) : SClass a M χ =
    ((∀ i j l, KClass a M (χ i j l)) ∧ ∀ i j l x, χ i j l x = χ i l j x) := rfl
example (χ : Tens) (x : R3) (A B : Fin 3 → ℂ) :
    tAct χ x A B = fun i => ∑ j, ∑ l, ((χ i j l x : ℝ) : ℂ) * A j * B l := rfl
example (χ χo : Tens) (k r₀ : ℝ) (v u₁ u₂ : VF) : IsSmallSolS χ χo k r₀ v u₁ u₂ =
    (ContDiffOn ℝ 2 u₁ cubeQc ∧ ContDiffOn ℝ 2 u₂ cubeQc ∧
      (∀ x ∈ cubeQ, curlW (curlW u₁) x - ((k ^ 2 : ℝ) : ℂ) • u₁ x =
        (2 : ℂ) • tAct χo x (fun j => (starRingEnd ℂ) (u₁ x j)) (u₂ x)) ∧
      (∀ x ∈ cubeQ, curlW (curlW u₂) x - ((4 * k ^ 2 : ℝ) : ℂ) • u₂ x =
        tAct χ x (u₁ x) (u₁ x)) ∧
      (∀ x ∈ cubeQc, ∀ i, (x i = 0 ∨ x i = π) → ∀ j, j ≠ i → u₁ x j = v x j ∧ u₂ x j = 0) ∧
      W2PNormLe (fun x => u₁ x - v x) r₀ ∧ W2PNormLe u₂ r₀) := rfl
example (k ρ₀ r₀ δ : ℝ) (χ χo χ' χo' : Tens) : SDataClose k ρ₀ r₀ δ χ χo χ' χo' =
    ∀ v, IsMaxData k v → C4LeV v ρ₀ → ∃ u₁ u₂ u₁' u₂' : VF,
      IsSmallSolS χ χo k r₀ v u₁ u₂ ∧ IsSmallSolS χ' χo' k r₀ v u₁' u₂' ∧
        tanCurlSq (fun x => u₂ x - u₂' x) ≤ δ ^ 2 := rfl
