/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.SpecialSetsExistence

/-!
# Tests for `CSLibExt.Computability.Decidability.SpecialSetsExistence`
-/

namespace CSLibExtTest.Computability.Decidability.SpecialSetsExistence

open Cslib.Decidability

/--
info: 'Cslib.Decidability.simple_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms simple_exists

/--
info: 'Cslib.Decidability.immune_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms immune_exists

/--
info: 'Cslib.Decidability.creative_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms creative_complete

end CSLibExtTest.Computability.Decidability.SpecialSetsExistence
