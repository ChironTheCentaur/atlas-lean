/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PhaselessPatchTheorem3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.PhaselessPatchTheorem3D`

Axiom guards for Theorem B on a patch of the sphere, its non-emptiness check, the patch-to-sphere
step, the great-circle geometry, the holomorphic continuation along a circle and the identity
theorem on the strip; the frozen statement used verbatim.
-/

open MathlibExt.Analysis.Scattering.PhaselessSphere3D
open MathlibExt.Analysis.Scattering.PhaselessCircleContinuation3D

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessSphere3D.phaselessPatchUniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phaselessPatchUniqueness

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessSphere3D.phaselessPatch_hyp_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phaselessPatch_hyp_nonempty

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessSphere3D.intensity_eq_of_patch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms intensity_eq_of_patch

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessSphere3D.exists_circle_through' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_circle_through

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessCircleContinuation3D.differentiableOn_circF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiableOn_circF

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessCircleContinuation3D.eq_zero_of_eq_zero_near_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_eq_zero_near_zero

example : PhaselessPatchUniqueness := phaselessPatchUniqueness
