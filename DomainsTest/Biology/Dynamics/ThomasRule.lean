/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ThomasRule

/-!
# Thomas' Rule and Gale–Nikaido Univalence: API and Soundness Checks

Verifies that `gale_nikaido_injOn`, `eq_of_principalMinors_nonneg`, and `exists_hasPositiveCircuit`
depend only on standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace DomainsTest.Biology.Dynamics.ThomasRule

open Domains.Biology.Dynamics.ThomasRule

/--
info: 'Domains.Biology.Dynamics.ThomasRule.gale_nikaido_injOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gale_nikaido_injOn

/--
info: 'Domains.Biology.Dynamics.ThomasRule.eq_of_principalMinors_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_principalMinors_nonneg

/--
info: 'Domains.Biology.Dynamics.ThomasRule.exists_hasPositiveCircuit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_hasPositiveCircuit

end DomainsTest.Biology.Dynamics.ThomasRule
