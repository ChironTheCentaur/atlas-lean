/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamChain3D

set_option autoImplicit false

/-! # Tests for `CTAGaussianBeamChain3D`

Axiom guards for every public result.
-/

open MathlibExt.Analysis.Scattering.CTAGaussianBeamChain3D

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamChain3D.yz2_add_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms yz2_add_smul

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamChain3D.dirDeriv_succ_comp_yz2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirDeriv_succ_comp_yz2

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamChain3D.dT_comp_chart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dT_comp_chart

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamChain3D.ctaGradPair_comp_chart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ctaGradPair_comp_chart

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamChain3D.dT_dT_comp_chart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dT_dT_comp_chart

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamChain3D.ctaLaplacian_comp_chart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ctaLaplacian_comp_chart
