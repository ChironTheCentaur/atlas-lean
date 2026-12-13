/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Algebra.ExoticUnitsC2C2C2C6Wanted

namespace MathlibExtTest.Algebra.HigmanExoticUnits

open MathlibExt.Algebra.ExoticUnitsC2C2C2C6Wanted

example : ¬ conjecture := conjecture_refuted

/--
info: 'MathlibExt.Algebra.ExoticUnitsC2C2C2C6Wanted.conjecture_refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conjecture_refuted

end MathlibExtTest.Algebra.HigmanExoticUnits
