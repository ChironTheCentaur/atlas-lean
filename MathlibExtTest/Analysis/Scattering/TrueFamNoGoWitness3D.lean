/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.TrueFamNoGoWitness3D

/-! Axiom guards for `TrueFamNoGoCore3D` and `TrueFamNoGoWitness3D` (the red control of the (c′)
restatement of `TrueFam`). -/

namespace MathlibExtTest.Analysis.Scattering.TrueFamNoGoWitness3D

open MathlibExt.Analysis.Scattering.TrueFamNoGoCore3D
open MathlibExt.Analysis.Scattering.TrueFamNoGoWitness3D

/--
info: 'MathlibExt.Analysis.Scattering.TrueFamNoGoCore3D.no_frame_geodesic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_frame_geodesic

/--
info: 'MathlibExt.Analysis.Scattering.TrueFamNoGoWitness3D.no_geodesicOn_launch' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_geodesicOn_launch

/--
info: 'MathlibExt.Analysis.Scattering.TrueFamNoGoWitness3D.trueFamAll_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trueFamAll_empty

end MathlibExtTest.Analysis.Scattering.TrueFamNoGoWitness3D
