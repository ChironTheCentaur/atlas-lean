/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.ChordNullControls3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ChordNullControls3D`
-/

namespace MathlibExtTest.ChordNullControls3D

open MathlibExt.Analysis.Scattering.ChordNullControls3D

/--
info: 'MathlibExt.Analysis.Scattering.ChordNullControls3D.not_chordNull_bump'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_chordNull_bump

/--
info: 'MathlibExt.Analysis.Scattering.ChordNullControls3D.measurePreserving_flatΦ'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurePreserving_flatΦ

/--
info: 'MathlibExt.Analysis.Scattering.ChordNullControls3D.isGGeodesicOn_line'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isGGeodesicOn_line

/--
info: 'MathlibExt.Analysis.Scattering.ChordNullControls3D.map_flat'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms map_flat

end MathlibExtTest.ChordNullControls3D
