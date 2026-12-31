/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ShellConvexProfiles3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ShellConvexProfiles3D`

Axiom guards.
-/

namespace MathlibExtTest.Analysis.Scattering.ShellConvexProfiles3D

/--
info: 'MathlibExt.Analysis.Scattering.ShellConvexProfiles3D.contDiff_ramp'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellConvexProfiles3D.contDiff_ramp

/--
info: 'MathlibExt.Analysis.Scattering.ShellConvexProfiles3D.pumpInt_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellConvexProfiles3D.pumpInt_le

/--
info: 'MathlibExt.Analysis.Scattering.ShellConvexProfiles3D.abs_deriv_tail_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellConvexProfiles3D.abs_deriv_tail_le

/--
info: 'MathlibExt.Analysis.Scattering.ShellConvexProfiles3D.exists_bound_deriv_smoothTransition'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellConvexProfiles3D.exists_bound_deriv_smoothTransition

end MathlibExtTest.Analysis.Scattering.ShellConvexProfiles3D
