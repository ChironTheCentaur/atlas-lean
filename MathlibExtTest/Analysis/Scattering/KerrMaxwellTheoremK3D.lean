/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.KerrMaxwellTheoremK3D

/-!
# Tests for Theorem K (rung R5)

Axiom guards for the R5 results and for `kerrStabThmK`, a twin of the frozen statement
`KerrStabThmK` written out by hand (checked by `rfl`), and twins of the R5 tail and size lemmas.
-/

open Set Real
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.c4LeV_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms c4LeV_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.parseval_split8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms parseval_split8

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.numericK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms numericK

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.kerrStab_of_PK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kerrStab_of_PK

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.kerrStabThmK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kerrStabThmK

/-- Twin of the frozen statement (R0, #1430 @ ccc9717cb), written out by hand. -/
example : KerrStabThmK ↔
    ∀ a : ℝ, 0 < a → a < π / 2 → ∀ M : ℝ, 0 < M → ∀ k : ℝ, 0 < k →
      (∃ m : ℤ, k ^ 2 = m + 1 / 2) →
      ∃ C : ℝ, 0 < C ∧ ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ ρ₀ r₀ : ℝ, 0 < ρ₀ → 0 < r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
        ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧
          ∀ q q' : R3 → ℝ, KClass a M q → KClass a M q' →
          ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → KDataClose k ρ₀ r₀ δ q q' →
            √(∫ x in cubeQ, (q x - q' x) ^ 2) ≤ C * Real.log (1 / δ) ^ (-4 : ℝ) :=
  Iff.rfl

/-- Theorem K, used through the hand-written twin. -/
example : ∀ a : ℝ, 0 < a → a < π / 2 → ∀ M : ℝ, 0 < M → ∀ k : ℝ, 0 < k →
      (∃ m : ℤ, k ^ 2 = m + 1 / 2) →
      ∃ C : ℝ, 0 < C ∧ ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ ρ₀ r₀ : ℝ, 0 < ρ₀ → 0 < r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
        ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧
          ∀ q q' : R3 → ℝ, KClass a M q → KClass a M q' →
          ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → KDataClose k ρ₀ r₀ δ q q' →
            √(∫ x in cubeQ, (q x - q' x) ^ 2) ≤ C * Real.log (1 / δ) ^ (-4 : ℝ) :=
  kerrStabThmK

/-- The explicit constant: `C = √(1+36M²)(40π)⁴` for every `(a, M, k)` with Lemma P_K. -/
example {a M k : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (hk : 0 < k)
    (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ ρ₀ r₀ : ℝ, 0 < ρ₀ → 0 < r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧
        ∀ q q' : R3 → ℝ, KClass a M q → KClass a M q' →
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → KDataClose k ρ₀ r₀ δ q q' →
          √(∫ x in cubeQ, (q x - q' x) ^ 2) ≤
            √(1 + 36 * M ^ 2) * (40 * π) ^ 4 * Real.log (1 / δ) ^ (-4 : ℝ) :=
  kerrStab_of_PK ha hk (kerrPKInput_holds ha ha2 M hk hk2)

/-- Twin of the `T⁻⁸` tail. -/
example {a : ℝ} (ha : 0 < a) {g : R3 → ℝ} (hg : ContDiff ℝ 4 g) (hs : tsupport g ⊆ cubeK a)
    {T B : ℝ} (hT : 0 < T) (hB : ∀ k, kn k < T → ‖cf g k‖ ≤ B) :
    ((2 * π) ^ 3)⁻¹ * ∫ x, g x ^ 2 ≤ (2 * ⌈T⌉₊ + 1) ^ 3 * B ^ 2 +
      (T ^ 8)⁻¹ * ∑ i, ∑ j, ((2 * π) ^ 3)⁻¹ * ∫ x, (lap (pd i (pd j g)) x) ^ 2 :=
  parseval_split8 ha hg hs hT hB

/-- Twin of Lemma X_K (Lean form). -/
example (ζ p : Fin 3 → ℂ) :
    C4LeV (planeWave ζ p) (‖p‖ * Real.exp (π * zN ζ) * (1 + zN ζ) ^ 4) :=
  c4LeV_planeWave ζ p
