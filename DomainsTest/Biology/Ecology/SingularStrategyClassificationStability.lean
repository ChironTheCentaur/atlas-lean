/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.SingularStrategyClassificationStability

/-!
# Tests for ESS-stability and invasion potential of singular strategies
-/

open WantedExt.Biology.Ecology.SingularStrategyClassificationWanted

/--
info: 'WantedExt.Biology.Ecology.SingularStrategyClassificationWanted.uninvadable_of_syy_neg_and_invadable_of_syy_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uninvadable_of_syy_neg_and_invadable_of_syy_pos

/--
info: 'WantedExt.Biology.Ecology.SingularStrategyClassificationWanted.invades_nearby_residents' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invades_nearby_residents
