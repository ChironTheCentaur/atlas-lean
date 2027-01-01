/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.ChordNullSubShell3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ChordNullSubShell3D`

The axiom guard of the shell's C1 theorem. Its analysis and the non-vacuity of its hypotheses
(a nonzero smooth potential on straight lines) are in the core's test
(`MathlibExtTest.Analysis.Scattering.ChordNullSubCore3D`); here the hypotheses are exactly the end
theorem's `D.bdry` and `D.nullS`.
-/

namespace MathlibExtTest.ChordNullSubShell3D

open MathlibExt.Analysis.Scattering.ChordNullSubShell3D

/--
info: 'MathlibExt.Analysis.Scattering.ChordNullSubShell3D.ShellData.nullSub_nullS'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellData.nullSub_nullS

/--
info: 'MathlibExt.Analysis.Scattering.ChordNullSubShell3D.isGeodOn_of_isGGeodesicOn'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isGeodOn_of_isGGeodesicOn

end MathlibExtTest.ChordNullSubShell3D
