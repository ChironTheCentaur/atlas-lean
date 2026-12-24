/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamSamePass3D

set_option autoImplicit false

/-! # Tests for `CTAGaussianBeamSamePass3D`

Axiom guards for the main results.
-/

open MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D.TubeInverseChart.eventually_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms TubeInverseChart.eventually_eq

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D.TubeInverseChart.cutW_eventuallyEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms TubeInverseChart.cutW_eventuallyEq
