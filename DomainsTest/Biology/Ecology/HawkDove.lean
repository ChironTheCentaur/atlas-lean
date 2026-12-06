/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.HawkDove

/-!
# Tests for the Hawk–Dove unique ESS theorems
-/

namespace DomainsTest.Biology.Ecology.HawkDove

/--
info: 'WantedExt.Biology.Ecology.HawkDoveWanted.isESS_iff_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms WantedExt.Biology.Ecology.HawkDoveWanted.isESS_iff_of_lt

/--
info: 'WantedExt.Biology.Ecology.HawkDoveWanted.isESS_iff_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms WantedExt.Biology.Ecology.HawkDoveWanted.isESS_iff_of_le

end DomainsTest.Biology.Ecology.HawkDove
