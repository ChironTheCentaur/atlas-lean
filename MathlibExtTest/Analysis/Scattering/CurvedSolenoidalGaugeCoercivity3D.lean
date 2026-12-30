/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CurvedSolenoidalGaugeCoercivity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.CurvedSolenoidalGaugeCoercivity3D`
-/

open MathlibExt.Analysis.Scattering.CurvedSolenoidalGaugeCoercivity3D
open MathlibExt.Analysis.Scattering.SolenoidalGaugeDecomposition3D
open MeasureTheory
open scoped InnerProductSpace

/--
info: 'MathlibExt.Analysis.Scattering.CurvedSolenoidalGaugeCoercivity3D.christoffel_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms christoffel_symm

/--
info: 'MathlibExt.Analysis.Scattering.CurvedSolenoidalGaugeCoercivity3D.frob_sub_self_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frob_sub_self_ge

/--
info: 'MathlibExt.Analysis.Scattering.CurvedSolenoidalGaugeCoercivity3D.frob_gammaV_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frob_gammaV_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedSolenoidalGaugeCoercivity3D.curved_korn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_korn

/--
info: 'MathlibExt.Analysis.Scattering.CurvedSolenoidalGaugeCoercivity3D.curved_korn_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_korn_pos

/--
info: 'MathlibExt.Analysis.Scattering.CurvedSolenoidalGaugeCoercivity3D.quadForm_gammaV' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadForm_gammaV

/--
info: 'MathlibExt.Analysis.Scattering.CurvedSolenoidalGaugeCoercivity3D.integral_curvedSymGrad_curve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_curvedSymGrad_curve

/--
info: 'MathlibExt.Analysis.Scattering.CurvedSolenoidalGaugeCoercivity3D.integral_curvedSymGrad_geodesic_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_curvedSymGrad_geodesic_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedSolenoidalGaugeCoercivity3D.rayTransform_add_curvedSymGrad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayTransform_add_curvedSymGrad

/--
info: 'MathlibExt.Analysis.Scattering.CurvedSolenoidalGaugeCoercivity3D.curved_korn_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_korn_const

/--
info: 'MathlibExt.Analysis.Scattering.CurvedSolenoidalGaugeCoercivity3D.integral_curvedSymGrad_geodesic_eq_zero_of_notMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_curvedSymGrad_geodesic_eq_zero_of_notMem

/-! ## Controls -/

/-- With `Γ = 0` the curved symmetric gradient is #1559's Euclidean one. -/
example (v : R3 → R3) (x : R3) : curvedSymGrad (fun _ _ _ _ => 0) v x = symGrad v x := by
  ext i j; simp [curvedSymGrad, gammaV]

/-- With `Γ = 0` straight lines are geodesics: `Γ(x)(w, w) = 0`. -/
example (x w : R3) : chrApply (fun _ _ _ _ => 0) x w = 0 := by
  ext k; simp [chrApply]

/-- The smallness condition is satisfiable: `G r = 1/21` gives a positive Korn constant. -/
example : 0 < 1 / 4 - 108 * (1 : ℝ) ^ 2 * (1 / 21) ^ 2 :=
  curved_korn_pos (by norm_num)

/-- ... and needed for this constant: at `G = 1`, `r = 1/20` the constant `1/4 − 108 G² r²` is
negative, so the bound says nothing. -/
example : 1 / 4 - 108 * (1 : ℝ) ^ 2 * (1 / 20) ^ 2 < 0 := by norm_num

/-- The pointwise bound `|a − b|² ≥ ½|a|² − |b|²` is sharp: equality at `a = 2b`. -/
example : ((1 : ℝ) - 1 / 2) ^ 2 = 1 / 2 * 1 ^ 2 - (1 / 2) ^ 2 := by norm_num

/-- Witness with `Γ ≢ 0`: `Γ ≡ 1/100` on the unit ball gives Korn constant `1/4 − 108/10⁴ > 0`
(the constant of `curved_korn_const` at `ε = 1/100`, `r = 1`). -/
example : 0 < 1 / 4 - 108 * (1 / 100 : ℝ) ^ 2 * 1 ^ 2 := by norm_num
