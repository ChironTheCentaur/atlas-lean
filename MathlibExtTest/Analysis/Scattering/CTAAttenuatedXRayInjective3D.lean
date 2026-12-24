/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAAttenuatedXRayInjective3D

set_option autoImplicit false

/-! # Tests for `CTAAttenuatedXRayInjective3D`

Axiom guards for the main results.
-/

open MathlibExt.Analysis.Scattering.CTAAttenuatedXRayInjective3D

/--
info: 'MathlibExt.Analysis.Scattering.CTAAttenuatedXRayInjective3D.eq_zero_of_attenuated_xray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAAttenuatedXRayInjective3D.eq_zero_of_attenuated_xray
