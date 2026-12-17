/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CutoffWeakForm3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.CutoffWeakForm3D`

Axiom hygiene checks for the cutoff weak form (rung E2b-1 of the explicit resolvent bound).
-/

namespace MathlibExtTest.Analysis.Scattering.CutoffWeakForm3D

open MathlibExt.Analysis.Scattering.CutoffWeakForm3D

/--
info: 'MathlibExt.Analysis.Scattering.CutoffWeakForm3D.cutoff_weak_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutoff_weak_identity

/--
info: 'MathlibExt.Analysis.Scattering.CutoffWeakForm3D.aestronglyMeasurable_cutoffCommutator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_cutoffCommutator

/--
info: 'MathlibExt.Analysis.Scattering.CutoffWeakForm3D.norm_cutoffCommutator_le_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cutoffCommutator_le_const

/--
info: 'MathlibExt.Analysis.Scattering.CutoffWeakForm3D.cutoff_weak_equation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutoff_weak_equation

end MathlibExtTest.Analysis.Scattering.CutoffWeakForm3D
