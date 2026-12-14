/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.MultigroupSISThreshold

/-!
# Lajmanovich–Yorke Multigroup SIS Threshold: API and Soundness Checks

Verifies that `exists_unique_solution`, `tendsto_zero_of_persistenceNumber_le_one`, and
`exists_endemic_of_one_lt_persistenceNumber` depend only on standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.MultigroupSISThreshold

open Domains.Biology.Epidemiology.MultigroupSISThreshold

/--
info: 'Domains.Biology.Epidemiology.MultigroupSISThreshold.exists_unique_solution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unique_solution

/--
info: 'Domains.Biology.Epidemiology.MultigroupSISThreshold.tendsto_zero_of_persistenceNumber_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_zero_of_persistenceNumber_le_one

/--
info: 'Domains.Biology.Epidemiology.MultigroupSISThreshold.exists_endemic_of_one_lt_persistenceNumber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_endemic_of_one_lt_persistenceNumber

end DomainsTest.Biology.Epidemiology.MultigroupSISThreshold
