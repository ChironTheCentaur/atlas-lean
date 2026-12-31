/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.GaugeOffDiag3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.GaugeOffDiag3D`
-/

open MathlibExt.Analysis.Scattering.GaugeOffDiag3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)

/-- The far kernel vanishes on the `ρ/2`-ball. -/
example (F ρ : ℝ) (hρ : 0 < ρ) (K : List (Fin 3)) : farKer F ρ K 0 = 0 :=
  farKer_eq_zero hρ K (by simp; positivity)

/-- The piece constant is positive. -/
example (F : ℝ) (hF : 0 < F) : 0 < pieceA F := pieceA_pos hF

/-- The cut-off is exactly `1` from distance `ρ` on. -/
example (ρ : ℝ) (hρ : 0 < ρ) (z : E3) (hz : ρ ≤ ‖z‖) : theta ρ z = 1 := theta_eq_one hρ hz

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOffDiag3D.monoQP_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms monoQP_eval

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOffDiag3D.fourier_pieceKer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_pieceKer

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOffDiag3D.norm_pieceKer_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_pieceKer_le

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOffDiag3D.norm_fderiv_pieceKer_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_fderiv_pieceKer_le

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOffDiag3D.fourier_convOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_convOp

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOffDiag3D.pOp_eq_convOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pOp_eq_convOp

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOffDiag3D.norm_thetaD_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_thetaD_le

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOffDiag3D.integral_norm_farKer_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_norm_farKer_le

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOffDiag3D.integral_norm_fderiv_farKer_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_norm_fderiv_farKer_le

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOffDiag3D.hasD_farConv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasD_farConv

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOffDiag3D.mulF_pOp_eq_far' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mulF_pOp_eq_far

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOffDiag3D.norm_convOp_le_maj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_convOp_le_maj

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOffDiag3D.weak_mul_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weak_mul_eq

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOffDiag3D.h1_offDiag_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms h1_offDiag_sum

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOffDiag3D.wSq_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wSq_sum_le

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOffDiag3D.h1_offDiag_trueOp_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms h1_offDiag_trueOp_sum
