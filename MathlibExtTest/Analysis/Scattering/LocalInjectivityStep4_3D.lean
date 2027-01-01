/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LocalInjectivityStep4_3D

/-! Axiom guards for `LocalInjectivityStep4_3D`. -/

namespace MathlibExtTest.Analysis.Scattering.LocalInjectivityStep4_3D

open MathlibExt.Analysis.Scattering.LocalInjectivityStep4_3D

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivityStep4_3D.psiX_sq_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms psiX_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivityStep4_3D.loop_close' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms loop_close

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivityStep4_3D.step4_collar_bound' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms step4_collar_bound

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivityStep4_3D.isOpen_cutZone' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isOpen_cutZone

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivityStep4_3D.psi_eq_zero_of_not_Ulat' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms psi_eq_zero_of_not_Ulat

end MathlibExtTest.Analysis.Scattering.LocalInjectivityStep4_3D
