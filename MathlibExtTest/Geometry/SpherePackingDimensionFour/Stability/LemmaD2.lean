/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.LemmaD2

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Stability.LemmaD2`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Bridge.kappaA_eq_cos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.kappaA_eq_cos

/--
info:
'D4Packing.Bridge.kappaA_mono'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.kappaA_mono

/--
info:
'D4Packing.Bridge.crosscap_core'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.crosscap_core

/--
info:
'D4Packing.Bridge.lem_crosscap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.lem_crosscap

/--
info:
'D4Packing.Bridge.two_defects_le_sigma'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.two_defects_le_sigma

/--
info:
'D4Packing.Bridge.lem_crosscap_sigma'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.lem_crosscap_sigma

/--
info:
'D4Packing.Bridge.Frame.strong''
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.Frame.strong'

/--
info:
'D4Packing.Bridge.Frame.eps_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.Frame.eps_eq

/--
info:
'D4Packing.Bridge.lem_crosscap_rank'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.lem_crosscap_rank
