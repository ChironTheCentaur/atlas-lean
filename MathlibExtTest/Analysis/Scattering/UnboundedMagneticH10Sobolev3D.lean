/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticH10Sobolev3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

local notation "R3" => EuclideanSpace ℝ (Fin 3)

open MeasureTheory Metric Filter Topology Module
open scoped ENNReal NNReal Convolution
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothTests3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticH10Sobolev3D

/-! Statement freeze and axiom audit for UnboundedMagneticH10Sobolev3D. -/

/-- `exists_gns_six`, as stated. -/
example : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ u : E3 → ℂ, ContDiff ℝ 1 u → HasCompactSupport u →
    eLpNorm u 6 volume ≤ K * ∑ j, eLpNorm (pd j u) 2 volume := by
  apply exists_gns_six <;> assumption

/-- `exists_eLpNorm_six_le_weak`, as stated. -/
example : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ {w : E3 → ℂ} {G : Fin 3 → E3 → ℂ},
    MemLp w 2 volume → (∀ j, MemLp (G j) 2 volume) →
    (∀ θ, IsTest θ → ∀ j, ∫ x, w x * pd j θ x = -∫ x, G j x * θ x) →
    (∀ᵐ x ∂volume, x ∉ ball (0 : E3) 1 → w x = 0) →
    eLpNorm w 6 volume ≤ K * ∑ j, eLpNorm (G j) 2 volume := by
  apply exists_eLpNorm_six_le_weak <;> assumption

/-- `exists_eLpNorm_two_le_weak`, as stated. -/
example : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ {w : E3 → ℂ} {G : Fin 3 → E3 → ℂ},
    MemLp w 2 volume → (∀ j, MemLp (G j) 2 volume) →
    (∀ θ, IsTest θ → ∀ j, ∫ x, w x * pd j θ x = -∫ x, G j x * θ x) →
    (∀ᵐ x ∂volume, x ∉ ball (0 : E3) 1 → w x = 0) →
    eLpNorm w 2 volume ≤ K * ∑ j, eLpNorm (G j) 2 volume := by
  apply exists_eLpNorm_two_le_weak <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticH10Sobolev3D.exists_gns_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_gns_six

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticH10Sobolev3D.exists_eLpNorm_six_le_weak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_eLpNorm_six_le_weak

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticH10Sobolev3D.exists_eLpNorm_two_le_weak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_eLpNorm_two_le_weak

