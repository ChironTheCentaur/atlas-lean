/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SeparatePatchReflectionRep3D

/-! Axiom checks for `SeparatePatchReflectionRep3D` (separate-patch adjacent-face stability, rungs SS4-SS5). -/


/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchReflectionRep3D.abs_add_le_of_ball_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchReflectionRep3D.abs_add_le_of_ball_subset

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchReflectionRep3D.boxPoint_apply_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchReflectionRep3D.boxPoint_apply_self

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchReflectionRep3D.exists_glued_harmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchReflectionRep3D.exists_glued_harmonic

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchReflectionRep3D.exists_harmonic_oddRefl_rep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchReflectionRep3D.exists_harmonic_oddRefl_rep

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchReflectionRep3D.exists_rep_face' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchReflectionRep3D.exists_rep_face

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchReflectionRep3D.exists_rep_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchReflectionRep3D.exists_rep_lower

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchReflectionRep3D.exists_rep_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchReflectionRep3D.exists_rep_upper
