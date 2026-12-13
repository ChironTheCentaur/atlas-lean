/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.DeficiencyOneTheorem

set_option autoImplicit false

namespace MathlibExtTest.Biology.Dynamics.DeficiencyOneTheorem

open MathlibExt.Biology.Dynamics.ComplexBalanced

/--
info: 'MathlibExt.Biology.Dynamics.ComplexBalanced.ReactionNetwork.eq_of_pos_steadyState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ReactionNetwork.eq_of_pos_steadyState

/--
info: 'MathlibExt.Biology.Dynamics.ComplexBalanced.ReactionNetwork.existsUnique_pos_steadyState_of_isWeaklyReversible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ReactionNetwork.existsUnique_pos_steadyState_of_isWeaklyReversible

end MathlibExtTest.Biology.Dynamics.DeficiencyOneTheorem
