/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticStabilityWitness3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.UnboundedMagneticStabilityWitness3D`

Axiom guards, and the non-vacuity statement: for every parameter choice the class of Theorem A
contains a potential.
-/

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

/-- The class of Theorem A is non-empty for every parameter choice. -/
example : ∀ ε₀ s t M : ℝ, ∃ P : MagPot, HabMagClass ε₀ s t M P :=
  fun ε₀ s t M => ⟨magPotZero, habMagClass_zero ε₀ s t M⟩

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.habMagClass_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habMagClass_zero

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.IsH10B.eq_zero_of_isMagSolB_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsH10B.eq_zero_of_isMagSolB_zero

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.IsH10B.integral_mul_test_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsH10B.integral_mul_test_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.grad_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms grad_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.grad_eq_zero_on_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms grad_eq_zero_on_ball

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.IsH10B.grad_eq_zero_off' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsH10B.grad_eq_zero_off

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.IsH10B.conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsH10B.conj

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.IsH10B.integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsH10B.integrable

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.slobNorm_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slobNorm_zero

