/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CombesThomasCollar3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.CombesThomasCollar3D`
-/

open MeasureTheory Real MathlibExt.Analysis.Scattering.CombesThomasCollar3D

/-- The truncated weight is below its limit and below the truncation level. -/
example (a t : ℝ) : eN a 2 t ≤ exp (a * t) ∧ eN a 2 t ≤ 2 :=
  ⟨eN_le_exp a two_pos t, eN_le_N a two_pos t⟩

/-- The model's pure exponential solves `v' + λ v = 0`. -/
example : modelT 1 (v₀ 1) = fun _ => 0 := modelT_v₀ 1

/-- Control: at `a = λ = 1` the weighted norm of the model solution is infinite. -/
example (t₂ : ℝ) (ht₂ : 0 ≤ t₂) :
    ∫⁻ z in {z | t₂ ≤ id z}, ENNReal.ofReal (exp (2 * 1 * (id z - t₂)) * ‖v₀ 1 z‖ ^ 2) ∂μhalf =
      ⊤ :=
  model_weighted_eq_top le_rfl ht₂

/--
info: 'MathlibExt.Analysis.Scattering.CombesThomasCollar3D.CTSetting.collar_decay'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CTSetting.collar_decay

/--
info: 'MathlibExt.Analysis.Scattering.CombesThomasCollar3D.collar_decay_control'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms collar_decay_control
