/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeOverlap3D

set_option autoImplicit false

/-! # Tests for `CTAGaussianBeamTubeOverlap3D`

Axiom guards for the main results.
-/

open MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeOverlap3D

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeOverlap3D.exists_delta_overlap_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_delta_overlap_subset

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeOverlap3D.exists_crossingPatches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_crossingPatches

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeOverlap3D.isTransversalPatch_mono_kappa' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isTransversalPatch_mono_kappa

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeOverlap3D.cutW_eq_of_strip_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutW_eq_of_strip_subset

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeOverlap3D.cutBeam_eq_of_strip_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutBeam_eq_of_strip_subset
