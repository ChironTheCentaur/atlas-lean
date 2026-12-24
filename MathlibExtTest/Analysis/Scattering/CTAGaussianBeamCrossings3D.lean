/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamCrossings3D

set_option autoImplicit false

/-! # Tests for `CTAGaussianBeamCrossings3D`

Axiom guards for the main results.
-/

open MathlibExt.Analysis.Scattering.CTAGaussianBeamCrossings3D

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCrossings3D.crossingSet_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crossingSet_finite

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCrossings3D.crossing_transversal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crossing_transversal

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCrossings3D.crossing_sin_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crossing_sin_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCrossings3D.exists_crossing_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_crossing_gap

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCrossings3D.noShortPeriod_of_nonTrapping' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noShortPeriod_of_nonTrapping

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCrossings3D.odeGlobalFlow_add_const_of_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms odeGlobalFlow_add_const_of_neg

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCrossings3D.hasDerivAt_traj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_traj

