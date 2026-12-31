/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ThinCapAttA3Proof3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ThinCapAttA3Proof3D`

Axiom guard on the unconditional `WA3`.
-/

open MathlibExt.Analysis.Scattering.ThinCapAttA3Proof3D

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapAttA3Proof3D.wa3_proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wa3_proved
