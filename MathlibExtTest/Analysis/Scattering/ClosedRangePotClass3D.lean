/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ClosedRangePotClass3D

/-! Axiom guards for `ClosedRangePotClass3D`. -/

namespace MathlibExtTest.Analysis.Scattering.ClosedRangePotClass3D

open MathlibExt.Analysis.Scattering.ClosedRangePotClass3D

/--
info: 'MathlibExt.Analysis.Scattering.ClosedRangePotClass3D.aligned_class' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms aligned_class

/--
info: 'MathlibExt.Analysis.Scattering.ClosedRangePotClass3D.poincare_class' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms poincare_class

/--
info: 'MathlibExt.Analysis.Scattering.ClosedRangePotClass3D.dom_seq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dom_seq

/--
info: 'MathlibExt.Analysis.Scattering.ClosedRangePotClass3D.closedRangePot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms closedRangePot

/--
info: 'MathlibExt.Analysis.Scattering.ClosedRangePotClass3D.closedRangePot_K₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms closedRangePot_K₁

end MathlibExtTest.Analysis.Scattering.ClosedRangePotClass3D
