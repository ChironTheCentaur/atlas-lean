/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.SchaeferGordon

/-!
# Tests for Schaefer's maximum sustainable yield and Gordon's bionomic equilibrium
-/

namespace DomainsTest.Biology.Ecology.SchaeferGordon

/--
info: 'WantedExt.Biology.Ecology.SchaeferGordonWanted.naturalIncrease_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WantedExt.Biology.Ecology.SchaeferGordonWanted.naturalIncrease_le

/--
info: 'WantedExt.Biology.Ecology.SchaeferGordonWanted.bionomicEquilibrium_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WantedExt.Biology.Ecology.SchaeferGordonWanted.bionomicEquilibrium_iff

end DomainsTest.Biology.Ecology.SchaeferGordon
