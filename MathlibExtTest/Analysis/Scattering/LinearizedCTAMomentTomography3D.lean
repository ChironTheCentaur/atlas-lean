/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LinearizedCTAMomentTomography3D

set_option autoImplicit false

/-! # Tests for `LinearizedCTAMomentTomography3D`

Checks of the moment algebra and axiom guards for the main results.
-/

open MathlibExt.Analysis.Scattering.LinearizedCTAMomentTomography3D

/-- The degree-two trigonometric polynomial `cos θ` has no mode of order `3`. -/
example : (∫ θ in (-Real.pi)..Real.pi, (0 + 1 * Real.cos θ + 0 * Real.sin θ +
    0 * Real.cos (2 * θ) + 0 * Real.sin (2 * θ)) * Real.cos ((3 : ℕ) * θ)) = 0 :=
  (trig2_modes_eq_zero 0 1 0 0 0 le_rfl).1

/-- The binomial split at order `0` is the plain double integral. -/
example (g : ℝ → ℝ → ℂ) : zc 1 2 ^ 0 * g 1 2 = g 1 2 := by simp

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCTAMomentTomography3D.laplaceMoment_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LinearizedCTAMomentTomography3D.laplaceMoment_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCTAMomentTomography3D.moment_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LinearizedCTAMomentTomography3D.moment_identity

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCTAMomentTomography3D.momentF_modes_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LinearizedCTAMomentTomography3D.momentF_modes_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCTAMomentTomography3D.momentInv_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LinearizedCTAMomentTomography3D.momentInv_succ

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCTAMomentTomography3D.exists_moment_potentials' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LinearizedCTAMomentTomography3D.exists_moment_potentials

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCTAMomentTomography3D.exists_moment_potentials_of_zeroData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.LinearizedCTAMomentTomography3D.exists_moment_potentials_of_zeroData
