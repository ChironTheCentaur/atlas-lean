/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ShellConvexChordTransfer3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ShellConvexChordTransfer3D`

Axiom guards.
-/

namespace MathlibExtTest.Analysis.Scattering.ShellConvexChordTransfer3D

/--
info: 'MathlibExt.Analysis.Scattering.ShellConvexChordTransfer3D.not_isMaxOn_of_sphereConvex'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellConvexChordTransfer3D.not_isMaxOn_of_sphereConvex

/--
info: 'MathlibExt.Analysis.Scattering.ShellConvexChordTransfer3D.nullG_of_innerChordData'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellConvexChordTransfer3D.nullG_of_innerChordData

/--
info: 'MathlibExt.Analysis.Scattering.ShellConvexChordTransfer3D.energy_const'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellConvexChordTransfer3D.energy_const

end MathlibExtTest.Analysis.Scattering.ShellConvexChordTransfer3D
