/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HeadlineInputReductions3D

/-! Axiom guards for `HeadlineInputReductions3D`. -/

namespace MathlibExtTest.Analysis.Scattering.HeadlineInputReductions3D

open MathlibExt.Analysis.Scattering.HeadlineInputReductions3D

/--
info: 'MathlibExt.Analysis.Scattering.HeadlineInputReductions3D.h1Box_le_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms h1Box_le_of_finite

/--
info: 'MathlibExt.Analysis.Scattering.HeadlineInputReductions3D.hm1Box_le_of_boxes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hm1Box_le_of_boxes

/--
info: 'MathlibExt.Analysis.Scattering.HeadlineInputReductions3D.hZero_of_boxes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hZero_of_boxes

end MathlibExtTest.Analysis.Scattering.HeadlineInputReductions3D
