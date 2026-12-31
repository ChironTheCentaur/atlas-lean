/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PhaselessSeparation3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.PhaselessSeparation3D`

Axiom guards for the separation lemma, its non-emptiness check and the overlap counterexample,
and the frozen statement used verbatim.
-/

open MathlibExt.Analysis.Scattering.PhaselessSeparation3D

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessSeparation3D.phaselessSeparation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phaselessSeparation

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessSeparation3D.phaselessSeparation_hyp_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phaselessSeparation_hyp_nonempty

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessSeparation3D.not_phaselessSeparation_of_overlap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_phaselessSeparation_of_overlap

/-- The proved theorem is the frozen statement. -/
example : PhaselessSeparation := phaselessSeparation
