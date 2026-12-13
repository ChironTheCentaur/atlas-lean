/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.HomologicalAlgebra.CohomologyRankIdentities

/-!
# Tests for cohomology rank identities
-/

open MathlibExt.HomologicalAlgebra.CohomologyRankWanted

/--
info: 'MathlibExt.HomologicalAlgebra.CohomologyRankWanted.connecting_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms connecting_rank

/--
info: 'MathlibExt.HomologicalAlgebra.CohomologyRankWanted.homologyMap_rank_block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms homologyMap_rank_block

/--
info: 'MathlibExt.HomologicalAlgebra.CohomologyRankWanted.homologyMap_rank_mappingCone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms homologyMap_rank_mappingCone
