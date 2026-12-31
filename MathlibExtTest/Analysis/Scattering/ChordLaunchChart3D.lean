/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ChordLaunchChart3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ChordLaunchChart3D`

* Axiom guards for every theorem of the module.
-/

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.ChordLaunchChart3D.geodesicOn_dist_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordLaunchChart3D.geodesicOn_dist_le

/--
info: 'MathlibExt.Analysis.Scattering.ChordLaunchChart3D.expMap_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordLaunchChart3D.expMap_zero

/--
info: 'MathlibExt.Analysis.Scattering.ChordLaunchChart3D.chordTransform_eq_chart'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordLaunchChart3D.chordTransform_eq_chart

/--
info: 'MathlibExt.Analysis.Scattering.ChordLaunchChart3D.integral_Ioo_split'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordLaunchChart3D.integral_Ioo_split

/--
info: 'MathlibExt.Analysis.Scattering.ChordLaunchChart3D.integrableOn_clm_apply'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordLaunchChart3D.integrableOn_clm_apply

/--
info: 'MathlibExt.Analysis.Scattering.ChordLaunchChart3D.coordProj_apply'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordLaunchChart3D.coordProj_apply

/--
info: 'MathlibExt.Analysis.Scattering.ChordLaunchChart3D.sum_coordProj'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordLaunchChart3D.sum_coordProj

/--
info: 'MathlibExt.Analysis.Scattering.ChordLaunchChart3D.inner_transform_sheets'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordLaunchChart3D.inner_transform_sheets
