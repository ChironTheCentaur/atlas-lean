/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.BlumTheorems
import CSLibExt.Computability.Decidability.HierarchyStrictness

/-!
# Tests for `BlumTheorems` and `HierarchyStrictness`
-/

namespace CSLibExtTest.Computability.Decidability.BlumAndHierarchy

open Cslib.Decidability

/--
info: 'Cslib.Decidability.blum_compression' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms blum_compression

/--
info: 'Cslib.Decidability.blum_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms blum_gap

/--
info: 'Cslib.Decidability.hierarchy_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hierarchy_strict

end CSLibExtTest.Computability.Decidability.BlumAndHierarchy
