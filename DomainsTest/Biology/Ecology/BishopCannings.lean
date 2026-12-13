/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.BishopCannings

/-!
# Tests for the Bishop–Cannings theorem and Haigh's condition
-/

namespace DomainsTest.Biology.Ecology.BishopCannings

/--
info: 'WantedExt.Biology.Ecology.BishopCanningsWanted.not_isESS_of_support_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WantedExt.Biology.Ecology.BishopCanningsWanted.not_isESS_of_support_subset

/--
info: 'WantedExt.Biology.Ecology.BishopCanningsWanted.haigh_condition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WantedExt.Biology.Ecology.BishopCanningsWanted.haigh_condition

/--
info: 'WantedExt.Biology.Ecology.BishopCanningsWanted.isESS_of_regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WantedExt.Biology.Ecology.BishopCanningsWanted.isESS_of_regular

end DomainsTest.Biology.Ecology.BishopCannings
