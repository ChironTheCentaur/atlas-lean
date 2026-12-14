/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.GDifferenceBasesBounds

namespace MathlibExt.Combinatorics.GDifferenceBasesBoundsTest

/--
info: 'MetaMathlibExt.singer_product_diffBasis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MetaMathlibExt.singer_product_diffBasis

/--
info: 'MetaMathlibExt.boundedDiffSetNumber_le_one_add_mul_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MetaMathlibExt.boundedDiffSetNumber_le_one_add_mul_sqrt

/--
info: 'MetaMathlibExt.tendsto_boundedDiffSetNumber_div_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MetaMathlibExt.tendsto_boundedDiffSetNumber_div_sqrt

end MathlibExt.Combinatorics.GDifferenceBasesBoundsTest
