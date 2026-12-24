/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Topology.Maps.ProperLocalHomeomorph

set_option autoImplicit false

open MathlibExt.Topology.ProperLocalHomeomorph

/--
info: 'MathlibExt.Topology.ProperLocalHomeomorph.isCoveringMap_of_isProperMap_of_isLocalHomeomorph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCoveringMap_of_isProperMap_of_isLocalHomeomorph

/--
info: 'MathlibExt.Topology.ProperLocalHomeomorph.bijective_of_isCoveringMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bijective_of_isCoveringMap

/--
info: 'MathlibExt.Topology.ProperLocalHomeomorph.bijective_of_isProperMap_of_isLocalHomeomorph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bijective_of_isProperMap_of_isLocalHomeomorph

/--
info: 'MathlibExt.Topology.ProperLocalHomeomorph.bijOn_of_proper_of_isLocalHomeomorphOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bijOn_of_proper_of_isLocalHomeomorphOn

/--
info: 'MathlibExt.Topology.ProperLocalHomeomorph.isProperMap_restrict_of_isCompact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isProperMap_restrict_of_isCompact

/--
info: 'MathlibExt.Topology.ProperLocalHomeomorph.bijOn_of_hasStrictFDerivAt_of_proper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bijOn_of_hasStrictFDerivAt_of_proper
