/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamPairLimit3D

set_option autoImplicit false

/-! # Tests for `CTAGaussianBeamPairLimit3D`

Axiom guards for the main results.
-/

open MathlibExt.Analysis.Scattering.CTAGaussianBeamPairLimit3D

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamPairLimit3D.cutW_mul_star_cutW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutW_mul_star_cutW

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamPairLimit3D.injOn_tubeChartR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms injOn_tubeChartR

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamPairLimit3D.xPhase_mk3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms xPhase_mk3

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamPairLimit3D.tendsto_cutBeam_pair_xray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_cutBeam_pair_xray
