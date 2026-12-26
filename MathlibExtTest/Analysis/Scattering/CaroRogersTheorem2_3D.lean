/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CaroRogersTheorem2_3D

open MeasureTheory Real SchwartzMap FourierTransform LineDeriv Laplacian
open scoped SchwartzMap
open MathlibExt.Analysis.Scattering.CaroRogersFourierMultiplier3D
open MathlibExt.Analysis.Scattering.CaroRogersMultiplierCommutator3D
open MathlibExt.Analysis.Scattering.CaroRogersCarlemanY1Schwartz3D
open MathlibExt.Analysis.Scattering.CaroRogersPhiCommutator3D
open MathlibExt.Analysis.Scattering.CaroRogersCutoffCommutator3D
open MathlibExt.Analysis.Scattering.CaroRogersTheorem2_3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersTheorem2_3D.crPPhi_mulChi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crPPhi_mulChi

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersTheorem2_3D.laplacian_mulChi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_mulChi

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersTheorem2_3D.thm2_arith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms thm2_arith

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersTheorem2_3D.norm_crPPhi_mulChi_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_crPPhi_mulChi_le

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersTheorem2_3D.mulChi_crChi_of_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mulChi_crChi_of_support

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersTheorem2_3D.crY_half_le_crPPhi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crY_half_le_crPPhi

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersTheorem2_3D.caroRogers_theorem2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms caroRogers_theorem2

/-- Theorem 2, restated by hand: the conjugated operator is written out in full. -/
example {R : ℝ} (hR : 1 ≤ R) :
    ∃ M₀ C : ℝ, 1 ≤ M₀ ∧ 0 ≤ C ∧ ∀ M τ : ℝ, M₀ ≤ M → 8 * M * R < τ →
      ∀ u : 𝓢(R3, ℂ), (∀ x : R3, R < |x 2| → u x = 0) →
        ‖(crMD M τ (1 / 2) u).toLp 2‖ ≤ C * ‖(crMD M τ (-(1 / 2))
          (-(Δ u) + ((2 * τ : ℝ) : ℂ) • ∂_{e2} u - ((τ ^ 2 : ℝ) : ℂ) • u
            + ((2 * M : ℝ) : ℂ) • mulX2 (∂_{e2} u) + ((M : ℝ) : ℂ) • u
            - ((2 * τ * M : ℝ) : ℂ) • mulX2 u - ((M ^ 2 : ℝ) : ℂ) • mulX2 (mulX2 u))).toLp 2‖ := by
  obtain ⟨M₀, C, h1, h2, h⟩ := caroRogers_theorem2 hR
  refine ⟨M₀, C, h1, h2, fun M τ hM hτ u hu ↦ ?_⟩
  have := h M τ hM hτ u hu
  simpa only [crY, crPPhi, crPTau] using this
