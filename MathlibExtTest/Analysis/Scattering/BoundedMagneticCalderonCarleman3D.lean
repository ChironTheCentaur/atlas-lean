/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCarleman3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCarleman3D`

Axiom audits of the main results and frozen (`rfl`) copies of the definitions they are stated
with, so that a later rung consuming the estimate sees any drift.
-/

open MeasureTheory SchwartzMap LineDeriv ComplexConjugate
open scoped SchwartzMap
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCarleman3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCarleman3D.magCarlemanTarget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms magCarlemanTarget

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCarleman3D.kuCarleman' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kuCarleman

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCarleman3D.norm_magQ_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_magQ_le

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCarleman3D.magQ_crT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms magQ_crT

/-- Frozen perturbation integrand. -/
example (d d' : Fin 3 → R3 → ℂ) (c : R3 → ℂ) (u v : 𝓢(R3, ℂ)) (x : R3) :
    magDens d d' c u v x =
      (∑ j, d j x * ∂_{ej j} u x * conj (v x)) + (∑ j, d' j x * u x * conj (∂_{ej j} v x)) +
        c x * u x * conj (v x) := rfl

/-- Frozen perturbation form. -/
example (d d' : Fin 3 → R3 → ℂ) (c : R3 → ℂ) (u v : 𝓢(R3, ℂ)) :
    magQ d d' c u v = ∫ x, magDens d d' c u v x := rfl

/-- Frozen magnetic coefficients. -/
example (A : Fin 3 → R3 → ℂ) (q : R3 → ℂ) (ζ : Fin 3 → ℂ) (j : Fin 3) (x : R3) :
    kuDrift A j x = -Complex.I * A j x ∧ kuDrift' A j x = Complex.I * A j x ∧
      kuZero A q ζ x = (∑ j, A j x ^ 2) + q x + 2 * Complex.I * ∑ j, A j x * ζ j :=
  ⟨rfl, rfl, rfl⟩

/-- Frozen statement of the estimate. -/
example : MagCarlemanTarget ↔
    ∀ R B C₀ C₁ : ℝ, 0 < R → 0 ≤ B → 0 ≤ C₀ → 0 ≤ C₁ → ∃ C S : ℝ, 0 ≤ C ∧
      ∀ (ζ : Fin 3 → ℂ) (s : ℝ), S ≤ s → IsCRZeta ζ s →
      ∀ (d d' : Fin 3 → R3 → ℂ) (c : R3 → ℂ), (∀ j x, ‖d j x‖ ≤ B) → (∀ j x, ‖d' j x‖ ≤ B) →
      (∀ x, ‖c x‖ ≤ C₀ + C₁ * s) →
      ∀ u : 𝓢(R3, ℂ), (∀ x : R3, R < ‖x‖ → u x = 0) →
      ∀ N : ℝ, (∀ v : 𝓢(R3, ℂ),
          ‖crPair (crZetaOp ζ u) v + magQ d d' c u v‖ ≤ N * crX ζ s (1 / 2) v) →
        crX ζ s (1 / 2) u ≤ C * N := Iff.rfl

/-- The KU instance as stated (frozen). -/
example (R a Q₀ : ℝ) (hR : 0 < R) (ha : 0 ≤ a) (hQ : 0 ≤ Q₀) :
    ∃ C S : ℝ, 0 ≤ C ∧ ∀ (ζ : Fin 3 → ℂ) (s : ℝ), S ≤ s → IsCRZeta ζ s →
      ∀ (A : Fin 3 → R3 → ℂ) (q : R3 → ℂ), (∀ j x, ‖A j x‖ ≤ a) → (∀ x, ‖q x‖ ≤ Q₀) →
      ∀ u : 𝓢(R3, ℂ), (∀ x : R3, R < ‖x‖ → u x = 0) →
      ∀ N : ℝ, (∀ v : 𝓢(R3, ℂ), ‖crPair (crZetaOp ζ u) v +
          magQ (kuDrift A) (kuDrift' A) (kuZero A q ζ) u v‖ ≤ N * crX ζ s (1 / 2) v) →
        crX ζ s (1 / 2) u ≤ C * N :=
  kuCarleman R a Q₀ hR ha hQ
