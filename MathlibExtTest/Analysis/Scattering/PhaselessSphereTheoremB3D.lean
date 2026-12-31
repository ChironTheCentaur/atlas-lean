/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PhaselessSphereTheoremB3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.PhaselessSphereTheoremB3D`

Axiom guards for Theorem B (phaseless data on one sphere), its non-emptiness check, the
three-ball separation lemma and its non-emptiness check, the sphere step, mixed reciprocity and
the intensity expansion; the frozen statements used verbatim.
-/

open MathlibExt.Analysis.Scattering.PhaselessSphere3D

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessSphere3D.phaselessSphereUniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phaselessSphereUniqueness

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessSphere3D.phaselessSphere_hyp_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phaselessSphere_hyp_nonempty

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessSphere3D.phaselessSeparation3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phaselessSeparation3

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessSphere3D.phaselessSeparation3_hyp_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phaselessSeparation3_hyp_nonempty

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessSphere3D.farFieldAmplitude3D_eq_zero_of_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldAmplitude3D_eq_zero_of_sphere

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessSphere3D.flux_eq_zero_of_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flux_eq_zero_of_sphere

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessSphere3D.helmholtzVolumeRaw_totalField_eq_farFieldInt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzVolumeRaw_totalField_eq_farFieldInt

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessSphere3D.norm_sq_sub_one_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_sub_one_eq

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessSphere3D.scattered_eq_of_intensity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scattered_eq_of_intensity

/-- Theorem B, the frozen statement used verbatim. -/
example : PhaselessSphereUniqueness := phaselessSphereUniqueness

/-- The three-ball separation lemma, the frozen statement used verbatim. -/
example : PhaselessSeparation3 := phaselessSeparation3
