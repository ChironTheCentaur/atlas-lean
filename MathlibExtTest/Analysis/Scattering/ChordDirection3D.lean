/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ChordDirection3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ChordDirection3D`

* Axiom guards for every theorem of the module.
-/

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.ChordDirection3D.continuous_projPL'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordDirection3D.continuous_projPL

/--
info: 'MathlibExt.Analysis.Scattering.ChordDirection3D.chordM_apply'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordDirection3D.chordM_apply

/--
info: 'MathlibExt.Analysis.Scattering.ChordDirection3D.continuousOn_chordM'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordDirection3D.continuousOn_chordM

/--
info: 'MathlibExt.Analysis.Scattering.ChordDirection3D.inner_chord_sheets'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordDirection3D.inner_chord_sheets

/--
info: 'MathlibExt.Analysis.Scattering.ChordDirection3D.slope_smul_pos'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordDirection3D.slope_smul_pos

/--
info: 'MathlibExt.Analysis.Scattering.ChordDirection3D.slope_smul_neg'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordDirection3D.slope_smul_neg

/--
info: 'MathlibExt.Analysis.Scattering.ChordDirection3D.gaussCut_neg'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordDirection3D.gaussCut_neg

/--
info: 'MathlibExt.Analysis.Scattering.ChordDirection3D.inner_normL_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordDirection3D.inner_normL_eq

/--
info: 'MathlibExt.Analysis.Scattering.ChordDirection3D.inner_normL_eq_of_capWeight'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordDirection3D.inner_normL_eq_of_capWeight
