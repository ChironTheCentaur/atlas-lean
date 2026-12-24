/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamJacobi

set_option autoImplicit false

/-! # Tests for `CTAGaussianBeamJacobi`

Axiom guards for the main results.
-/

open MathlibExt.Analysis.Scattering.CTAGaussianBeamJacobi

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamJacobi.exists_prufer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_prufer

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamJacobi.exists_jacobi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_jacobi
