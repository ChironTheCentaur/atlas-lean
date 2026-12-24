/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamChartBridge3D

set_option autoImplicit false

/-! # Tests for `CTAGaussianBeamChartBridge3D`

Axiom guards for every public result.
-/

open MathlibExt.Analysis.Scattering.CTAGaussianBeamChartBridge3D

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamChartBridge3D.exists_tubeInverseChart_cutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_tubeInverseChart_cutoff

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamChartBridge3D.contDiff_one_tubeChart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_one_tubeChart
