/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ThinCapAttA7

/-!
# Tests for `MathlibExt.Analysis.Scattering.ThinCapAttA7`

The inverse identity on the identity weight and on `2 • id`, and axiom guards on `WA7Measurable`
and its lemmas.
-/

open MathlibExt.Analysis.Scattering.ThinCapAttA7
open MathlibExt.Analysis.Scattering.ThinCapAttDefs3D

/-- The identity is its own inverse. -/
example (x : Vec 2) :
    (ContinuousLinearMap.id ℝ (Vec 2)) ((ContinuousLinearMap.id ℝ (Vec 2)).inverse x) = x :=
  apply_inverse_apply isUnit_one x

/-- `2 • id` is a unit, and its inverse undoes it. -/
example (x : Vec 2) :
    ((2 : ℝ) • ContinuousLinearMap.id ℝ (Vec 2))
      (((2 : ℝ) • ContinuousLinearMap.id ℝ (Vec 2)).inverse x) = x :=
  apply_inverse_apply (Units.mk ((2 : ℝ) • ContinuousLinearMap.id ℝ (Vec 2))
    ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Vec 2)) (by ext; simp [smul_smul])
    (by ext; simp [smul_smul])).isUnit x

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapAttA7.wa7_measurable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wa7_measurable

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapAttA7.abs_wCapForm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_wCapForm_le

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapAttA7.wChordIntegral_eq_zero' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wChordIntegral_eq_zero
