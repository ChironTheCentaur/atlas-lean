/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D`
-/

open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D.exteriorMagDataSubset_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exteriorMagDataSubset_refl

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D.curlEqDistr_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curlEqDistr_refl

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D.isMagSol_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isMagSol_zero

open MeasureTheory Metric in
/-- Frozen statement: later rungs must prove exactly this. -/
example : KrupchykUhlmannUniqueness3D =
    ∀ R R' : ℝ, 0 < R → R < R' →
    ∀ (A₁ A₂ : Fin 3 → R3 → ℂ) (q₁ q₂ : R3 → ℂ),
      (∀ j, IsBddMagPot R (A₁ j)) → (∀ j, IsBddMagPot R (A₂ j)) →
      IsBddMagPot R q₁ → IsBddMagPot R q₂ →
      ExteriorMagDataSubset R R' A₁ q₁ A₂ q₂ →
      CurlEqDistr A₁ A₂ ∧ q₁ =ᵐ[volume] q₂ := rfl

open MeasureTheory Metric in
/-- Frozen solution notion. -/
example (R' : ℝ) (A : Fin 3 → R3 → ℂ) (q u : R3 → ℂ) : IsMagSol R' A q u =
    ∃ G : Fin 3 → R3 → ℂ, HasWeakGradIn R' u G ∧ ∀ φ, IsTestIn R' φ →
      (∑ j, ∫ x, (-Complex.I * G j x + A j x * u x) * (Complex.I * pd j φ x + A j x * φ x)) +
        ∫ x, q x * u x * φ x = 0 := rfl

open MeasureTheory Metric in
/-- Frozen data relation. -/
example (R R' : ℝ) (A₁ A₂ : Fin 3 → R3 → ℂ) (q₁ q₂ : R3 → ℂ) :
    ExteriorMagDataSubset R R' A₁ q₁ A₂ q₂ =
    ∀ u₁, IsMagSol R' A₁ q₁ u₁ → ∃ u₂, IsMagSol R' A₂ q₂ u₂ ∧
      ∀ᵐ x ∂volume, x ∈ ball (0 : R3) R' → x ∉ closedBall (0 : R3) R → u₂ x = u₁ x := rfl

open MeasureTheory Metric in
/-- Frozen potential class. -/
example (R : ℝ) (f : R3 → ℂ) : IsBddMagPot R f =
    (MemLp f ⊤ volume ∧ ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) R → f x = 0) := rfl

/-- Frozen curl relation. -/
example (A₁ A₂ : Fin 3 → R3 → ℂ) : CurlEqDistr A₁ A₂ =
    ∀ φ, IsTest φ → ∀ j k : Fin 3,
      ∫ x, (A₁ k x - A₂ k x) * pd j φ x = ∫ x, (A₁ j x - A₂ j x) * pd k φ x := rfl

open MeasureTheory Metric in
/-- Frozen `H¹` notion, tests and partial derivative. -/
example (R' : ℝ) (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) : HasWeakGradIn R' u G =
    (MemLp u 2 (volume.restrict (ball (0 : R3) R')) ∧
    (∀ j, MemLp (G j) 2 (volume.restrict (ball (0 : R3) R'))) ∧
    ∀ φ, IsTestIn R' φ → ∀ j, ∫ x, u x * pd j φ x = -∫ x, G j x * φ x) := rfl

open MeasureTheory Metric in
example (R' : ℝ) (φ : R3 → ℂ) : IsTestIn R' φ =
    (ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ ball (0 : R3) R') := rfl

example (φ : R3 → ℂ) : IsTest φ = (ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ) := rfl

example (j : Fin 3) (φ : R3 → ℂ) (x : R3) :
    pd j φ x = fderiv ℝ φ x (EuclideanSpace.single j 1) := rfl
