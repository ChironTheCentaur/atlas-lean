/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAHiddenWallCarleman3D

set_option autoImplicit false

/-! # Tests for `CTAHiddenWallCarleman3D`

Axiom guards for the main results.
-/

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenWallCarleman3D.wall_pointwise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenWallCarleman3D.wall_pointwise

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenWallCarleman3D.wall_carleman' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenWallCarleman3D.wall_carleman

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenWallCarleman3D.wallConj_exp_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenWallCarleman3D.wallConj_exp_mul

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenWallCarleman3D.wall_unique_continuation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenWallCarleman3D.wall_unique_continuation
