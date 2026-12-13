/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShortEgyptianFractionsExistence

/-!
# Tests for Egyptian fraction existence theorems
-/

namespace MathlibExtTest.NumberTheory.ShortEgyptianFractionsExistence

/--
info: 'EgyptianFraction.exists_expansion_one_with_denominator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms EgyptianFraction.exists_expansion_one_with_denominator

/--
info: 'EgyptianFraction.exists_expansion_of_proper_rational' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms EgyptianFraction.exists_expansion_of_proper_rational

end MathlibExtTest.NumberTheory.ShortEgyptianFractionsExistence
