/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ScatConeFTC3D

/-! Axiom guards and a use of the absorbed `L²` form for `ScatConeFTC3D`. -/

open MeasureTheory Set MathlibExt.Analysis.Scattering.ScatConeFTC3D

/--
info: 'MathlibExt.Analysis.Scattering.ScatConeFTC3D.cone_ftc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cone_ftc

/--
info: 'MathlibExt.Analysis.Scattering.ScatConeFTC3D.cone_l2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cone_l2

/--
info: 'MathlibExt.Analysis.Scattering.ScatConeFTC3D.cone_l2_absorb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cone_l2_absorb

/--
info: 'MathlibExt.Analysis.Scattering.ScatConeFTC3D.cone_ftc_margin_needed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cone_ftc_margin_needed

/-- The wrong-sign control at `L = 1`. -/
example : ¬ (‖Complex.exp (-(0 : ℝ))‖ ≤ Real.exp (-(1 * 1)) * ‖Complex.exp (-((1 : ℝ) : ℂ))‖ +
    ∫ s in (0 : ℝ)..1, Real.exp (-(1 * s)) * ‖(0 : ℂ)‖) :=
  cone_ftc_wrong_sign one_pos
