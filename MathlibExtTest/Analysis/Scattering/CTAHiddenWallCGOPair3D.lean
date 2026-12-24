/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAHiddenWallCGOPair3D

set_option autoImplicit false

/-! # Tests for `CTAHiddenWallCGOPair3D`

Axiom guards for the main results.
-/

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenWallCGOPair3D.exists_odd_cgo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenWallCGOPair3D.exists_odd_cgo

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenWallCGOPair3D.hiddenWall_pairing_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenWallCGOPair3D.hiddenWall_pairing_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenWallCGOPair3D.oddAmp_residual_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenWallCGOPair3D.oddAmp_residual_le

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenWallCGOPair3D.hiddenWall_leading_limit_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenWallCGOPair3D.hiddenWall_leading_limit_eq_zero
