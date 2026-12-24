/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DKSUCurvedCalderonNoXray3D

set_option autoImplicit false

/-! # Tests for `DKSUCurvedCalderonNoXray3D`

Axiom guards for the main results.
-/

open MathlibExt.Analysis.Scattering.DKSUCurvedCalderonNoXray3D

/--
info: 'MathlibExt.Analysis.Scattering.DKSUCurvedCalderonNoXray3D.continuous_ctaPotential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_ctaPotential

/--
info: 'MathlibExt.Analysis.Scattering.DKSUCurvedCalderonNoXray3D.ctaXRay_eq_zero_of_beams' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ctaXRay_eq_zero_of_beams

/--
info: 'MathlibExt.Analysis.Scattering.DKSUCurvedCalderonNoXray3D.dksu_curved_calderon_3D_of_beams' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dksu_curved_calderon_3D_of_beams
