/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamEscape3D

set_option autoImplicit false

/-! # Tests for `CTAGaussianBeamEscape3D`

Axiom guards for the main results.
-/

open MathlibExt.Analysis.Scattering.CTAGaussianBeamEscape3D

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamEscape3D.eq_zero_of_not_mem_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_not_mem_square

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamEscape3D.eq_zero_of_not_mem_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_not_mem_box

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamEscape3D.eq_zero_of_escape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_escape

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamEscape3D.eq_zero_of_escape_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_escape_neg

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamEscape3D.injOn_of_deriv_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms injOn_of_deriv_close

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamEscape3D.exists_injOn_short' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_injOn_short
