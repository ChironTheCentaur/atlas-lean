/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CartesianSquareManyOneReducibleKourovka4Problem20a

/-!
# Tests for Kourovka Notebook Problem 4.20(a) refutation
-/

open MathlibExt.GroupTheory.CartesianSquareManyOneReducibleKourovka4Problem20aWanted

/--
info: 'MathlibExt.GroupTheory.CartesianSquareManyOneReducibleKourovka4Problem20aWanted.cartesianSquareManyOneReducible_refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cartesianSquareManyOneReducible_refuted
