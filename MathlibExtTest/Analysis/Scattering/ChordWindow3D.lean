/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ChordWindow3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ChordWindow3D`

* Axiom guards for every theorem of the module.
-/

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.ChordWindow3D.norm_vel_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordWindow3D.norm_vel_le

/--
info: 'MathlibExt.Analysis.Scattering.ChordWindow3D.dist_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordWindow3D.dist_le

/--
info: 'MathlibExt.Analysis.Scattering.ChordWindow3D.exitT_ge'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordWindow3D.exitT_ge

/--
info: 'MathlibExt.Analysis.Scattering.ChordWindow3D.chordTransform_eq_window'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordWindow3D.chordTransform_eq_window

/--
info: 'MathlibExt.Analysis.Scattering.ChordWindow3D.window_ge'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordWindow3D.window_ge

/--
info: 'MathlibExt.Analysis.Scattering.ChordWindow3D.CollarMetricBounds.mono'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordWindow3D.CollarMetricBounds.mono

/--
info: 'MathlibExt.Analysis.Scattering.ChordWindow3D.pullField_chord_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordWindow3D.pullField_chord_eq_zero
