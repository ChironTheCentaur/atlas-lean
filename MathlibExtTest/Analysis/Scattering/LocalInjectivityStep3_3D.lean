/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LocalInjectivityStep3_3D

/-! Axiom guards for `LocalInjectivityStep3_3D`. -/

namespace MathlibExtTest.Analysis.Scattering.LocalInjectivityStep3_3D

open MathlibExt.Analysis.Scattering.LocalInjectivityStep3_3D

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivityStep3_3D.pot_part' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pot_part

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivityStep3_3D.divF_solProj_eq_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms divF_solProj_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivityStep3_3D.step3_P_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms step3_P_zero

end MathlibExtTest.Analysis.Scattering.LocalInjectivityStep3_3D
