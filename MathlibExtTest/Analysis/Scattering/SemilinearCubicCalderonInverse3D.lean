/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SemilinearCubicCalderonInverse3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.SemilinearCubicCalderonInverse3D

/--
info: 'MathlibExt.Analysis.Scattering.SemilinearCubicCalderonInverse3D.memLp_val_harmLift_of_isHarm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_val_harmLift_of_isHarm

/--
info: 'MathlibExt.Analysis.Scattering.SemilinearCubicCalderonInverse3D.exists_unique_smallSol_of_isHarm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unique_smallSol_of_isHarm

/--
info: 'MathlibExt.Analysis.Scattering.SemilinearCubicCalderonInverse3D.isHarm_of_div_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isHarm_of_div_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.SemilinearCubicCalderonInverse3D.dtnCubic_add_H10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dtnCubic_add_H10

/--
info: 'MathlibExt.Analysis.Scattering.SemilinearCubicCalderonInverse3D.abs_dtnCubic_smul_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_dtnCubic_smul_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.SemilinearCubicCalderonInverse3D.integral_cubic_eq_of_dtnCubic_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_cubic_eq_of_dtnCubic_eq

/--
info: 'MathlibExt.Analysis.Scattering.SemilinearCubicCalderonInverse3D.integral_mul_eq_of_cubic_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_eq_of_cubic_eq

/--
info: 'MathlibExt.Analysis.Scattering.SemilinearCubicCalderonInverse3D.isHarm_expC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isHarm_expC

/--
info: 'MathlibExt.Analysis.Scattering.SemilinearCubicCalderonInverse3D.isHarm_expS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isHarm_expS

/--
info: 'MathlibExt.Analysis.Scattering.SemilinearCubicCalderonInverse3D.integral_cos_sin_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_cos_sin_eq

/--
info: 'MathlibExt.Analysis.Scattering.SemilinearCubicCalderonInverse3D.ae_eq_of_integral_cos_sin_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_eq_of_integral_cos_sin_eq

/--
info: 'MathlibExt.Analysis.Scattering.SemilinearCubicCalderonInverse3D.semilinear_cubic_calderon_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms semilinear_cubic_calderon_uniqueness

/--
info: 'MathlibExt.Analysis.Scattering.SemilinearCubicCalderonInverse3D.semilinear_cubic_calderon_uniqueness_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms semilinear_cubic_calderon_uniqueness_all

/-! Non-vacuity: weakly harmonic test data exist (constants and the Calderón exponentials). -/

example (L : ℝ) (hL : 0 < L) : IsHarm L hL (fun _ => (3 : ℝ)) := isHarm_const hL 3

example (L : ℝ) (hL : 0 < L) (k : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3) :
    ∃ μ, IsHarm L hL (expC μ k) ∧ IsHarm L hL (expS μ k) := by
  obtain ⟨μ, h1, h2⟩ := exists_null_partner k
  exact ⟨μ, isHarm_expC hL h1 h2, isHarm_expS hL h1 h2⟩
