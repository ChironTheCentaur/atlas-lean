/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.KerrKSize3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.KerrKSize3D`

Axiom guards for the imaginary-part plane-wave size (rung R2 of `kerr-k`), and a real wave of
length `k` along `x₁` with polarization `e₃`.
-/

open MeasureTheory Set Real
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.c4LeV_planeWave_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms c4LeV_planeWave_im

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.c4LeV_planeWave_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms c4LeV_planeWave_real

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.sizeKI_le_sizeK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sizeKI_le_sizeK

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.zIm_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zIm_sq_le

/-- `e^{ikx₁} e₃` has `C⁴(Q̄)` size at most `(1 + 2k)⁴`. -/
example {k : ℝ} (hk : 0 ≤ k) :
    C4LeV (planeWave ![(k : ℂ), 0, 0] ![0, 0, 1]) ((1 + 2 * k) ^ 4) := by
  refine c4LeV_planeWave_real hk (fun i => by fin_cases i <;> simp) ?_ ?_
  · exact norm_le_one_of_nsq (by simp [nsq, Fin.sum_univ_three])
  · simp [nsq, Fin.sum_univ_three, Complex.norm_real, sq_abs]
