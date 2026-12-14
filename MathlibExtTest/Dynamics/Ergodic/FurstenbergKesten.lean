/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ergodic.FurstenbergKesten

/-!
# The Furstenberg–Kesten Theorem: API and Soundness Checks

Verifies `MathlibExt.Dynamics.Ergodic.FurstenbergKesten.furstenberg_kesten` and its core lemmas
depend only on standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Dynamics.Ergodic.FurstenbergKesten

open MathlibExt.Dynamics.Ergodic.FurstenbergKesten

/--
info: 'MathlibExt.Dynamics.Ergodic.FurstenbergKesten.logNormProduct_add_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms logNormProduct_add_le

/--
info: 'MathlibExt.Dynamics.Ergodic.FurstenbergKesten.furstenberg_kesten' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms furstenberg_kesten

end MathlibExtTest.Dynamics.Ergodic.FurstenbergKesten
