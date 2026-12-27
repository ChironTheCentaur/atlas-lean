/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CaroRogersProp24R3

open MeasureTheory Real SchwartzMap FourierTransform LineDeriv Laplacian ComplexConjugate
open scoped SchwartzMap
open MathlibExt.Analysis.Scattering.CaroRogersFourierMultiplier3D
open MathlibExt.Analysis.Scattering.CaroRogersMultiplierCommutator3D
open MathlibExt.Analysis.Scattering.CaroRogersCarlemanY1Schwartz3D
open MathlibExt.Analysis.Scattering.CaroRogersPhiCommutator3D
open MathlibExt.Analysis.Scattering.CaroRogersCutoffCommutator3D
open MathlibExt.Analysis.Scattering.CaroRogersTheorem2_3D
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract
open MathlibExt.Analysis.Scattering.CaroRogersLemma23_3D
open MathlibExt.Analysis.Scattering.CaroRogersLinearWeight3D
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersProp24R3.crX0_half_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crX0_half_le

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersProp24R3.crY_half_le_crX0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crY_half_le_crX0

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersProp24R3.caroRogersR3Target_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms caroRogersR3Target_of

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersProp24R3.caroRogersR3Target_of_normalForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms caroRogersR3Target_of_normalForm

/-- `CRNormalForm` is verbatim the agreed normal-form statement (R5_INTERFACE.md). -/
example : CRNormalForm ↔ ∀ (ζ : Fin 3 → ℂ) (s : ℝ), IsCRZeta ζ s →
    ∃ T : 𝓢(R3, ℂ) → 𝓢(R3, ℂ), Function.Surjective T ∧
      (∀ u, crX ζ s (1 / 2) u = crX0 s (1 / 2) (T u)) ∧
      (∀ (R : ℝ) u, (∀ x : R3, R < ‖x‖ → u x = 0) → ∀ x : R3, R < |x 2| → T u x = 0) ∧
      ∀ (a : R3 → Fin 3 → ℝ), Continuous a → ∀ A : ℝ, (∀ x j, |a x j| ≤ A) →
        ∃ a' : R3 → Fin 3 → ℝ, Continuous a' ∧ (∀ x j, |a' x j| ≤ 3 * A) ∧
          ∀ u v, crPair (crZetaOp ζ u) v + crQForm a u v =
            crPair (crPTau s (T u)) (T v) + crQForm a' (T u) (T v) :=
  Iff.rfl

/-- `crX0` is verbatim the agreed normal-form weight. -/
example (τ b : ℝ) (u : 𝓢(R3, ℂ)) : crX0 τ b u =
    ‖(fourierMultiplierCLM ℂ (fun ξ ↦ ((Real.sqrt (Complex.normSq (pTau τ ξ) + τ ^ 2) ^ b : ℝ) : ℂ))
      u).toLp 2‖ := rfl

/-- The target: the unchanged contract of `CaroRogersProp24R3Contract`. -/
example (hL : CRLemma21) (hNF : CRNormalForm) : CaroRogersR3Target :=
  caroRogersR3Target_of hL hNF

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersProp24R3.caroRogersR3Target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms caroRogersR3Target

/-- The unconditional target, restated as the contract. -/
example : ∀ R A : ℝ, 0 < R → 0 ≤ A → ∃ C S : ℝ, HasCaroRogersR3Est R A C S := caroRogersR3Target
