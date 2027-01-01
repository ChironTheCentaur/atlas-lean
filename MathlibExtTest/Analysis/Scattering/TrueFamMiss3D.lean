/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.TrueFamMiss3D

/-! Axiom guards for `TrueFamMiss3D`. -/

namespace MathlibExtTest.Analysis.Scattering.TrueFamMiss3D

open MathlibExt.Analysis.Scattering.TrueFamMiss3D

/--
info: 'MathlibExt.Analysis.Scattering.TrueFamMiss3D.miss40' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms miss40

/--
info: 'MathlibExt.Analysis.Scattering.TrueFamMiss3D.capH_of_shell40' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms capH_of_shell40

end MathlibExtTest.Analysis.Scattering.TrueFamMiss3D
