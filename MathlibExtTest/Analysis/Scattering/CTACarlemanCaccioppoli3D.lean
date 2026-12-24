/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTACarlemanCaccioppoli3D

set_option autoImplicit false

/-! # Tests for `CTACarlemanCaccioppoli3D`

Axiom guards for the main results.
-/

open MathlibExt.Analysis.Scattering.CTACarlemanCaccioppoli3D

/--
info: 'MathlibExt.Analysis.Scattering.CTACarlemanCaccioppoli3D.wNorm_cutoff_dirDeriv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTACarlemanCaccioppoli3D.wNorm_cutoff_dirDeriv_le
