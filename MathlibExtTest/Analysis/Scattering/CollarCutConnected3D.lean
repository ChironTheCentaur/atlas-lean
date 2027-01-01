/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CollarCutConnected3D

/-! Axiom guards and controls for `CollarCutConnected3D`. -/

namespace MathlibExtTest.Analysis.Scattering.CollarCutConnected3D

open MathlibExt.Analysis.Scattering.CollarCutConnected3D

/--
info: 'MathlibExt.Analysis.Scattering.CollarCutConnected3D.isPreconnected_of_fibers' depends on
  axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isPreconnected_of_fibers

/--
info: 'MathlibExt.Analysis.Scattering.CollarCutConnected3D.isPreconnected_cutSet' depends on
  axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isPreconnected_cutSet

/--
info: 'MathlibExt.Analysis.Scattering.CollarCutConnected3D.axis_mem_cutSet' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms axis_mem_cutSet

end MathlibExtTest.Analysis.Scattering.CollarCutConnected3D
