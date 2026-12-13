/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.SmithFretwell

/-!
# Tests for the Smith–Fretwell optimal offspring size
-/

namespace DomainsTest.Biology.Ecology.SmithFretwell

/--
info: 'WantedExt.Biology.Ecology.SmithFretwellWanted.deriv_eq_div_of_isMaxOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WantedExt.Biology.Ecology.SmithFretwellWanted.deriv_eq_div_of_isMaxOn

/--
info: 'WantedExt.Biology.Ecology.SmithFretwellWanted.isMaxOn_iff_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WantedExt.Biology.Ecology.SmithFretwellWanted.isMaxOn_iff_div

end DomainsTest.Biology.Ecology.SmithFretwell
