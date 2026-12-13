/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.BevertonHoltCushingHenson

/-!
# Tests for Beverton–Holt convergence and the Cushing–Henson theorems
-/

namespace DomainsTest.Biology.Ecology.BevertonHoltCushingHenson

/--
info: 'WantedExt.Biology.Ecology.BevertonHoltCushingHensonWanted.tendsto_orbit_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WantedExt.Biology.Ecology.BevertonHoltCushingHensonWanted.tendsto_orbit_const

/--
info: 'WantedExt.Biology.Ecology.BevertonHoltCushingHensonWanted.exists_unique_periodic_attractor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WantedExt.Biology.Ecology.BevertonHoltCushingHensonWanted.exists_unique_periodic_attractor

/--
info: 'WantedExt.Biology.Ecology.BevertonHoltCushingHensonWanted.periodic_average_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WantedExt.Biology.Ecology.BevertonHoltCushingHensonWanted.periodic_average_lt

end DomainsTest.Biology.Ecology.BevertonHoltCushingHenson
