/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticQExponents3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.UnboundedMagneticQExponents3D`

Axiom guards, and the frozen statement (`ms9/qexp/STATEMENT_DRAFT.md`, E = n(bq + εZ)) restated in full.
-/

open Real
open MathlibExt.Analysis.Scattering.UnboundedMagneticQExponents3D

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticQExponents3D.qL_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms qL_rpow

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticQExponents3D.rowL' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rowL

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticQExponents3D.rowT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rowT

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticQExponents3D.rpow_le_of_le_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rpow_le_of_le_neg

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticQExponents3D.row_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms row_data

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticQExponents3D.one_add_log_rpow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_add_log_rpow_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticQExponents3D.one_add_log_rpow_le'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_add_log_rpow_le'

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticQExponents3D.qExponents_choice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms qExponents_choice


/-- The frozen statement, restated verbatim and discharged. -/
example (a θ θ' u₁ u₂ r cq c₁ N1 κ : ℝ) (n : ℕ) (ha : 0 < a) (hθ : 0 < θ)
    (hθ' : 0 < θ') (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hr : 0 < r) (hr1 : r < 1) (hcq : 0 < cq)
    (hc₁ : 0 < c₁) (hN1 : 0 ≤ N1) (hκ : 0 < κ) :
    ∃ γ₂ εZ bq cη cβ C₀ : ℝ, 0 < γ₂ ∧ γ₂ < 1 ∧ 0 < εZ ∧ 0 < bq ∧ 0 < cη ∧ 0 < cβ ∧ 0 ≤ C₀ ∧
      3 * bq < min (2 * cη) (cβ - 2 * bq) ∧
      ∀ T : ℝ, 1 ≤ T →
        let L := T ^ (1 / γ₂) / κ
        let E := (n : ℝ) * (bq + εZ)
        T ^ E * (T ^ bq * L ^ (-(2 * a / 3)) + T ^ (1 / 2 : ℝ) * L ^ (-(a / 2)) + T * L ^ (-a)
          + T ^ (1 / 2 : ℝ) * L ^ (-(a * θ)) + T ^ (1 - r) * L ^ (-(a * θ * u₁)) + L ^ (-(a * θ))
          + T ^ (1 / 2 : ℝ) * (L ^ (-(a * θ * u₂)) + T ^ (-r) * L ^ (-(a * θ')) + T ^ (-1 : ℝ))
          + T ^ (-(cq / 2)) + T ^ (-(r / 2))
          + T ^ N1 * Real.exp (-L + 4 * T)) ≤ C₀ * T ^ (-cη) ∧
        T * L ^ (-a) + (1 + Real.log T) ^ (1 / 3 : ℝ) * T ^ (1 - r) * L ^ (-(a * θ'))
          + T ^ (-(cq / 2)) + (1 + Real.log T) ^ (1 / 3 : ℝ) * T ^ (-(r / 2))
          + T ^ (-(2 * εZ)) + T ^ (-c₁) ≤ C₀ * T ^ (-cβ) :=
  qExponents_choice a θ θ' u₁ u₂ r cq c₁ N1 κ n ha hθ hθ' hu₁ hu₂ hr hr1 hcq hc₁ hN1 hκ
