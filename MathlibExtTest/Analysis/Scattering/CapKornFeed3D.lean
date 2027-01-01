/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CapKornFeed3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.CapKornFeed3D`

Axiom guards.
-/

namespace MathlibExtTest.Analysis.Scattering.CapKornFeed3D

/--
info: 'MathlibExt.Analysis.Scattering.CapKornFeed3D.eLpNorm_measureF_sq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapKornFeed3D.eLpNorm_measureF_sq

/--
info: 'MathlibExt.Analysis.Scattering.CapKornFeed3D.norm_sq_le_frob'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapKornFeed3D.norm_sq_le_frob

/--
info: 'MathlibExt.Analysis.Scattering.CapKornFeed3D.polar_korn_L2'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapKornFeed3D.polar_korn_L2

/--
info: 'MathlibExt.Analysis.Scattering.CapKornFeed3D.korn_closure_L2'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapKornFeed3D.korn_closure_L2

end MathlibExtTest.Analysis.Scattering.CapKornFeed3D
