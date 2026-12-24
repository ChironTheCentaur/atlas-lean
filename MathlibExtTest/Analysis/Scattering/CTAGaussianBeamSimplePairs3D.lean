/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamSimplePairs3D

set_option autoImplicit false

/-! # Tests for `CTAGaussianBeamSimplePairs3D`

Axiom guards for the main results.
-/

open MathlibExt.Analysis.Scattering.CTAGaussianBeamSimplePairs3D

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamSimplePairs3D.exists_tube_avoids' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_tube_avoids

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamSimplePairs3D.exists_end_cutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_end_cutoff

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamSimplePairs3D.exists_transverse_cutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_transverse_cutoff

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamSimplePairs3D.exists_compact_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_compact_extension

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamSimplePairs3D.ctaPotential_eq_zero_of_eventually_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ctaPotential_eq_zero_of_eventually_one

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamSimplePairs3D.hasCTABeamPairs_of_simple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasCTABeamPairs_of_simple

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamSimplePairs3D.dksu_curved_calderon_3D_simple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dksu_curved_calderon_3D_simple
