/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.BlumUnion

/-!
# Tests for Blum's union theorem
-/

namespace CSLibExtTest.Computability.Decidability.BlumUnionTests

/--
info: 'Cslib.Decidability.blum_union' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Decidability.blum_union

end CSLibExtTest.Computability.Decidability.BlumUnionTests
