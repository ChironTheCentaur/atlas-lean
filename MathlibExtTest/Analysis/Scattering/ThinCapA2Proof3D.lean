/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapA2Proof3D

/-!
# Tests for `ThinCapA2Proof3D`

Axiom guards: `a2` and `familyNearRest` use the standard axioms only. A statement check: `a2` has
exactly the type `A2Statement`.
-/

open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.ThinCapA2Proof3D

example : A2Statement := a2

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapA2Proof3D.a2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms a2

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapA2Proof3D.familyNearRest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms familyNearRest
