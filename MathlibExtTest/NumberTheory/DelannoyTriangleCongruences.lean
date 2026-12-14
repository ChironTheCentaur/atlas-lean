/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DelannoyTriangleCongruences

namespace MathlibExt.NumberTheory.DelannoyTriangleCongruencesTest

/--
info: 'MathlibExt.NumberTheory.DelannoyTriangleWanted.sum_two_pow_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.NumberTheory.DelannoyTriangleWanted.sum_two_pow_div

/--
info: 'MathlibExt.NumberTheory.DelannoyTriangleWanted.centralTrinomial_eq_generalizedCentralTrinomial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.NumberTheory.DelannoyTriangleWanted.centralTrinomial_eq_generalizedCentralTrinomial

/--
info: 'MathlibExt.NumberTheory.DelannoyTriangleWanted.sum_generalizedCentralTrinomial_div_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.NumberTheory.DelannoyTriangleWanted.sum_generalizedCentralTrinomial_div_pow

end MathlibExt.NumberTheory.DelannoyTriangleCongruencesTest
