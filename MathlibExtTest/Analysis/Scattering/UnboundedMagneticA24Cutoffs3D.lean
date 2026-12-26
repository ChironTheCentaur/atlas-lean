/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticA24Cutoffs3D

set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory Metric Set
open scoped ENNReal ComplexConjugate SchwartzMap ContDiff
open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA24Cutoffs3D
local notation "E3" => EuclideanSpace ℝ (Fin 3)

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! Test twin of `UnboundedMagneticA24Cutoffs3D`: the statements, re-applied, and their axioms. -/

example {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ φ : 𝓢(E3, ℂ), (∀ x ∈ closedBall (0 : E3) a, φ x = 1) ∧ (∀ x : E3, b ≤ ‖x‖ → φ x = 0) ∧
      tsupport (φ : E3 → ℂ) ⊆ closedBall 0 b ∧ HasCompactSupport (φ : E3 → ℂ) ∧
      (∀ x, conj (φ x) = φ x) ∧ (∀ x, ‖φ x‖ ≤ 1) :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Cutoffs3D.exists_bump ha hab

example (ψ : 𝓢(E3, ℂ)) (i : Fin 3) (x : E3) :
    ‖pd i (ψ : E3 → ℂ) x‖ ≤ SchwartzMap.seminorm ℝ 0 1 ψ :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Cutoffs3D.norm_pd_le ψ i x

example (θ : 𝓢(E3, ℂ))
    {χ ψ ψ' : 𝓢(E3, ℂ)} (hχc : HasCompactSupport (χ : E3 → ℂ))
    (hχ1 : ∀ x ∈ closedBall (0 : E3) 2, χ x = 1) {Rχ : ℝ}
    (hχs : tsupport (χ : E3 → ℂ) ⊆ closedBall 0 Rχ) {Rθ : ℝ} (hθ0 : ∀ x : E3, Rθ ≤ ‖x‖ → θ x = 0)
    (hχθ : ∀ x ∈ ball (0 : E3) Rθ, χ x = 1) (hθ : ∀ x ∈ ball (0 : E3) 2, θ x = 1)
    (hψc : HasCompactSupport (ψ : E3 → ℂ)) (hψr : ∀ x, conj (ψ x) = ψ x) (hψ1 : ∀ x, ‖ψ x‖ ≤ 1)
    (hψs : tsupport (ψ : E3 → ℂ) ⊆ closedBall 0 1) (hψ0 : ∀ x : E3, 9 / 10 ≤ ‖x‖ → ψ x = 0)
    (hψh : ∀ x : E3, ‖x‖ ≤ 1 / 2 → ψ x = 1) {Bd : ℝ} (hψd : ∀ i x, ‖pd i (ψ : E3 → ℂ) x‖ ≤ Bd)
    (hψ'c : HasCompactSupport (ψ' : E3 → ℂ)) (hψ'1 : ∀ x ∈ ball (0 : E3) (9 / 10), ψ' x = 1)
    (hψ's : tsupport (ψ' : E3 → ℂ) ⊆ closedBall 0 1)
    (hHQ : ∀ s ε₀ : ℝ, 1 / 3 < s → s < 1 → 0 ≤ ε₀ →
      UnboundedMagneticA24Export3D.HQStmtR s ε₀ θ ψ) :
    UnboundedMagStabThmA :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Cutoffs3D.thmA_of_cutoffs_HQ θ hχc hχ1 hχs hθ0 hχθ hθ hψc hψr hψ1 hψs hψ0 hψh hψd hψ'c hψ'1 hψ's hHQ

example : ∃ (θ χ ψ ψ' : 𝓢(E3, ℂ)) (Rχ Rθ Bd : ℝ),
    HasCompactSupport (χ : E3 → ℂ) ∧ (∀ x ∈ closedBall (0 : E3) 2, χ x = 1) ∧
    tsupport (χ : E3 → ℂ) ⊆ closedBall 0 Rχ ∧ (∀ x : E3, Rθ ≤ ‖x‖ → θ x = 0) ∧
    (∀ x ∈ ball (0 : E3) Rθ, χ x = 1) ∧ (∀ x ∈ ball (0 : E3) 2, θ x = 1) ∧
    HasCompactSupport (ψ : E3 → ℂ) ∧ (∀ x, conj (ψ x) = ψ x) ∧ (∀ x, ‖ψ x‖ ≤ 1) ∧
    tsupport (ψ : E3 → ℂ) ⊆ closedBall 0 1 ∧ (∀ x : E3, 9 / 10 ≤ ‖x‖ → ψ x = 0) ∧
    (∀ x : E3, ‖x‖ ≤ 1 / 2 → ψ x = 1) ∧ (∀ i x, ‖pd i (ψ : E3 → ℂ) x‖ ≤ Bd) ∧
    HasCompactSupport (ψ' : E3 → ℂ) ∧ (∀ x ∈ ball (0 : E3) (9 / 10), ψ' x = 1) ∧
    tsupport (ψ' : E3 → ℂ) ⊆ closedBall 0 1 ∧
    (∀ x ∈ ball (0 : E3) (9 / 10), θ x = 1) ∧ (∀ x ∈ closedBall (0 : E3) (4 / 5), ψ x = 1) :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Cutoffs3D.exists_thmA_cutoffs 

example (hF : HQTheoremR) : UnboundedMagStabThmA :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Cutoffs3D.unboundedMagStabThmA_of_HQ hF

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Cutoffs3D.exists_bump' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Cutoffs3D.exists_bump

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Cutoffs3D.norm_pd_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Cutoffs3D.norm_pd_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Cutoffs3D.thmA_of_cutoffs_HQ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Cutoffs3D.thmA_of_cutoffs_HQ

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Cutoffs3D.exists_thmA_cutoffs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Cutoffs3D.exists_thmA_cutoffs

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Cutoffs3D.unboundedMagStabThmA_of_HQ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Cutoffs3D.unboundedMagStabThmA_of_HQ
