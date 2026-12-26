/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CaroRogersNormalForm3D

open MathlibExt.Analysis.Scattering.CaroRogersNormalForm3D
open MathlibExt.Analysis.Scattering.CaroRogersFourierMultiplier3D
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract
open scoped SchwartzMap
open SchwartzMap

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `crX0` is the definition fixed in `R5_INTERFACE.md`, verbatim. -/
example (τ b : ℝ) (u : 𝓢(R3, ℂ)) : crX0 τ b u =
    ‖(fourierMultiplierCLM ℂ (fun ξ ↦ ((Real.sqrt (Complex.normSq (pTau τ ξ) + τ ^ 2) ^ b : ℝ) : ℂ))
      u).toLp 2‖ := rfl

/-- The interface statement of `R5_INTERFACE.md`, verbatim, for every CGO `ζ`. -/
example : ∀ (ζ : Fin 3 → ℂ) (s : ℝ), IsCRZeta ζ s →
    ∃ T : 𝓢(R3, ℂ) → 𝓢(R3, ℂ), Function.Surjective T ∧
      (∀ u, crX ζ s (1 / 2) u = crX0 s (1 / 2) (T u)) ∧
      (∀ (R : ℝ) u, (∀ x : R3, R < ‖x‖ → u x = 0) → ∀ x : R3, R < |x 2| → T u x = 0) ∧
      ∀ (a : R3 → Fin 3 → ℝ), Continuous a → ∀ A : ℝ, (∀ x j, |a x j| ≤ A) →
        ∃ a' : R3 → Fin 3 → ℝ, Continuous a' ∧ (∀ x j, |a' x j| ≤ 3 * A) ∧
          ∀ u v, crPair (crZetaOp ζ u) v + crQForm a u v =
            crPair (crPTau s (T u)) (T v) + crQForm a' (T u) (T v) :=
  fun _ _ hζ ↦ exists_crNormalForm hζ

/-- The hypothesis is satisfiable: `ζ = s (e₁ + i e₂)`-type vectors are CGO vectors. -/
example (s : ℝ) (hs : 0 < s) : IsCRZeta ![(s : ℂ), (s : ℂ) * Complex.I, 0] s := by
  refine ⟨hs, ?_, ?_, ?_⟩ <;> simp [Fin.sum_univ_three]

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersNormalForm3D.exists_crNormalForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_crNormalForm

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersNormalForm3D.pTau_eq_crZetaSym' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pTau_eq_crZetaSym

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersNormalForm3D.crQForm_crT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crQForm_crT

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersNormalForm3D.qG_crT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms qG_crT

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersNormalForm3D.fourier_crT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_crT

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersNormalForm3D.crX_eq_crX0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crX_eq_crX0
