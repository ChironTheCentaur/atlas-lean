/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ProjectedShuffleRetraction

namespace AlgebraicTopology.EilenbergZilber

/--
info: 'AlgebraicTopology.EilenbergZilber.ProjectedNonDistinguishedTermsVanish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ProjectedNonDistinguishedTermsVanish

/--
info: 'AlgebraicTopology.EilenbergZilber.ProjectedShuffleAlexanderWhitneyTermIdentity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ProjectedShuffleAlexanderWhitneyTermIdentity

end AlgebraicTopology.EilenbergZilber
