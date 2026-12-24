/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAHiddenFaceDtN3D

set_option autoImplicit false

/-! # Tests for `CTAHiddenFaceDtN3D`

Axiom guards for the main results.
-/

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenFaceDtN3D.conformal_liouville_hiddenFace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenFaceDtN3D.conformal_liouville_hiddenFace

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenFaceDtN3D.h1AnisoBilinC_lift_eq_of_hiddenFace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenFaceDtN3D.h1AnisoBilinC_lift_eq_of_hiddenFace

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenFaceDtN3D.hiddenFace_quasimode_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenFaceDtN3D.hiddenFace_quasimode_bound

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenFaceDtN3D.hiddenFace_schrodinger_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenFaceDtN3D.hiddenFace_schrodinger_bound
