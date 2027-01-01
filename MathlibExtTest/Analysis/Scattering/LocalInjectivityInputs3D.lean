/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LocalInjectivityInputs3D

/-! Axiom guards for `LocalInjectivityInputs3D`. -/

namespace MathlibExtTest.Analysis.Scattering.LocalInjectivityInputs3D

open MathlibExt.Analysis.Scattering.LocalInjectivityInputs3D

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivityInputs3D.localInjectivity_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms localInjectivity_four

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivityInputs3D.localInjectivity_of_boxes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms localInjectivity_of_boxes

end MathlibExtTest.Analysis.Scattering.LocalInjectivityInputs3D
