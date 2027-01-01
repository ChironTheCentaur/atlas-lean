/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.InvariantFlow3D
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tests for `MathlibExt.Analysis.Scattering.InvariantFlow3D`
-/

namespace MathlibExtTest.Analysis.Scattering.InvariantFlow3D

open MeasureTheory MathlibExt.Analysis.Scattering

/-- Control: no `InvariantFlow` has the zero density (where every map preserves `μ = 0`). -/
example {M : Type*} [MeasureSpace M] [Nonempty M] : ¬ ∃ fl : InvariantFlow M, fl.ρ = 0 := by
  rintro ⟨fl, h⟩
  exact fl.ρ_ne_zero (Classical.arbitrary M) (by simp [h])

/-- The identity flow with density `1` is an `InvariantFlow`. -/
example : InvariantFlow ℝ where
  Φ _ m := m
  Φ_zero _ := rfl
  Φ_add _ _ _ := rfl
  measurable_Φ := measurable_snd
  ρ := 1
  measurable_ρ := measurable_one
  ρ_pos _ := by simp
  ρ_lt_top _ := by simp
  liouville _ := MeasurePreserving.id _

/-! Axiom guards. -/

/-- info: 'MathlibExt.Analysis.Scattering.InvariantFlow.lintegral_comp_div' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvariantFlow.lintegral_comp_div

/-- info: 'MathlibExt.Analysis.Scattering.InvariantFlow.Φ_neg_Φ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvariantFlow.Φ_neg_Φ

end MathlibExtTest.Analysis.Scattering.InvariantFlow3D
